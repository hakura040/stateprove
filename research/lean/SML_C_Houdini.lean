/-
  OP-4 / OP-10 / OP-91: Soundness, Confluence, and Greatest-Fixpoint Completeness
  of Houdini (Flanagan & Leino 2001) used in SML's `prove` / `ic3ia.cjs`.

  Given a finite list of candidate invariant predicates `cands : List (S → Prop)`:
  1. `houdini_union_inductive`: the conjunction of two inductive subsets is inductive
     (proving uniqueness of the greatest inductive subset).
  2. `houdini_drop_init_safe`: if `p ∈ cs` fails initiation (`∃ s, Init s ∧ ¬ p s`),
     no inductive subset of `cs` can contain `p`.
  3. `houdini_drop_step_safe`: if `p ∈ cs` fails consecution relative to `conjOf cs`
     (`∃ s s', conjOf cs s ∧ Trans s s' ∧ ¬ p s'`), no inductive subset of `cs` can
     contain `p`.
  4. `houdini_fixpoint_greatest`: any sublist `res ⊆ cands` obtained by any sequence
     of valid Houdini drops that reaches a fixpoint (every remaining candidate passes
     initiation and consecution) is BOTH:
     - inductive (`IsInductive Init Trans (conjOf res)`), AND
     - the *unique greatest inductive subset* of `cands` (every inductive subset
       `sub ⊆ cands` satisfies `∀ p ∈ sub, p ∈ res`).
  5. `houdini_terminates_in_length`: any Houdini reduction terminates in at most
     `cands.length` drops.

  Standalone Lean 4.19.0 core (no Mathlib).
-/

namespace SML.C.Houdini

section General

variable {S : Type}

/-- Conjunction of a list of state predicates. -/
def conjOf (cs : List (S → Prop)) (s : S) : Prop :=
  ∀ p ∈ cs, p s

/-- A state predicate `I` is inductive for `(Init, Trans)`. -/
def IsInductive (Init : S → Prop) (Trans : S → S → Prop) (I : S → Prop) : Prop :=
  (∀ s, Init s → I s) ∧ (∀ s s', I s → Trans s s' → I s')

/-- Subset relation on candidate lists (by membership). -/
def SubListMem (sub sup : List (S → Prop)) : Prop :=
  ∀ p, p ∈ sub → p ∈ sup

theorem conjOf_antitone {sub sup : List (S → Prop)} (h : SubListMem sub sup) {s : S}
    (hsup : conjOf sup s) : conjOf sub s :=
  fun p hp => hsup p (h p hp)

/-- Closure under union: the union (`++`) of two inductive candidate lists is inductive. -/
theorem houdini_union_inductive {Init : S → Prop} {Trans : S → S → Prop}
    {cs1 cs2 : List (S → Prop)}
    (h1 : IsInductive Init Trans (conjOf cs1))
    (h2 : IsInductive Init Trans (conjOf cs2)) :
    IsInductive Init Trans (conjOf (cs1 ++ cs2)) := by
  constructor
  · intro s hInit p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h1.1 s hInit p hp1
    · exact h2.1 s hInit p hp2
  · intro s s' hconj ht p hp
    have hc1 : conjOf cs1 s := fun q hq => hconj q (List.mem_append_left cs2 hq)
    have hc2 : conjOf cs2 s := fun q hq => hconj q (List.mem_append_right cs1 hq)
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h1.2 s s' hc1 ht p hp1
    · exact h2.2 s s' hc2 ht p hp2

/-- Initiation counterexample eliminates `p` from *every* inductive subset. -/
theorem houdini_drop_init_safe {Init : S → Prop} {Trans : S → S → Prop}
    {sub : List (S → Prop)} {p : S → Prop}
    (hsub : IsInductive Init Trans (conjOf sub))
    (hfail : ∃ s, Init s ∧ ¬ p s) :
    p ∉ sub := by
  intro hp
  rcases hfail with ⟨s, hInit, hnp⟩
  exact hnp (hsub.1 s hInit p hp)

/-- Consecution counterexample relative to `cs` eliminates `p` from *every* inductive
    subset `sub ⊆ cs`. -/
theorem houdini_drop_step_safe {Init : S → Prop} {Trans : S → S → Prop}
    {sub cs : List (S → Prop)} {p : S → Prop}
    (hmem : SubListMem sub cs)
    (hsub : IsInductive Init Trans (conjOf sub))
    (hfail : ∃ s s', conjOf cs s ∧ Trans s s' ∧ ¬ p s') :
    p ∉ sub := by
  intro hp
  rcases hfail with ⟨s, s', hcs, ht, hnp⟩
  have hsub_s : conjOf sub s := conjOf_antitone hmem hcs
  exact hnp (hsub.2 s s' hsub_s ht p hp)

/-- One valid Houdini elimination step: remove a candidate `p` that fails either
    initiation or consecution relative to `cs`. -/
inductive HoudiniStep (Init : S → Prop) (Trans : S → S → Prop) :
    List (S → Prop) → List (S → Prop) → Prop where
  | dropInit (cs cs' : List (S → Prop)) (p : S → Prop)
      (hfail : ∃ s, Init s ∧ ¬ p s)
      (hsub : ∀ q, q ∈ cs' → q ∈ cs)
      (hkeep : ∀ q, q ∈ cs → q ≠ p → q ∈ cs')
      (hlen : cs'.length < cs.length) :
      HoudiniStep Init Trans cs cs'
  | dropStep (cs cs' : List (S → Prop)) (p : S → Prop)
      (hfail : ∃ s s', conjOf cs s ∧ Trans s s' ∧ ¬ p s')
      (hsub : ∀ q, q ∈ cs' → q ∈ cs)
      (hkeep : ∀ q, q ∈ cs → q ≠ p → q ∈ cs')
      (hlen : cs'.length < cs.length) :
      HoudiniStep Init Trans cs cs'

/-- Multi-step Houdini reduction trace. -/
inductive HoudiniRun (Init : S → Prop) (Trans : S → S → Prop) :
    List (S → Prop) → List (S → Prop) → Prop where
  | refl (cs : List (S → Prop)) : HoudiniRun Init Trans cs cs
  | step {cs1 cs2 cs3 : List (S → Prop)} :
      HoudiniStep Init Trans cs1 cs2 →
      HoudiniRun Init Trans cs2 cs3 →
      HoudiniRun Init Trans cs1 cs3

/-- Single Houdini step preserves every inductive subset `sub ⊆ cs1`. -/
theorem houdini_step_preserves_inductive {Init : S → Prop} {Trans : S → S → Prop}
    {cs1 cs2 sub : List (S → Prop)}
    (hst : HoudiniStep Init Trans cs1 cs2)
    (hmem : SubListMem sub cs1)
    (hsub : IsInductive Init Trans (conjOf sub)) :
    SubListMem sub cs2 := by
  cases hst with
  | dropInit p hfail _ hkeep _ =>
    have hnot : p ∉ sub := houdini_drop_init_safe hsub hfail
    intro q hq
    have hne : q ≠ p := fun heq => hnot (heq ▸ hq)
    exact hkeep q (hmem q hq) hne
  | dropStep p hfail _ hkeep _ =>
    have hnot : p ∉ sub := houdini_drop_step_safe hmem hsub hfail
    intro q hq
    have hne : q ≠ p := fun heq => hnot (heq ▸ hq)
    exact hkeep q (hmem q hq) hne

/-- Any Houdini run preserves every inductive subset of `cands` and produces a subset of `cands`. -/
theorem houdini_run_preserves_inductive {Init : S → Prop} {Trans : S → S → Prop}
    {cands res sub : List (S → Prop)}
    (hrun : HoudiniRun Init Trans cands res)
    (hmem : SubListMem sub cands)
    (hsub : IsInductive Init Trans (conjOf sub)) :
    SubListMem sub res := by
  induction hrun with
  | refl _ => exact hmem
  | step hst _ ih =>
    exact ih (houdini_step_preserves_inductive hst hmem hsub)

/-- Houdini Greatest-Fixpoint Completeness (Flanagan & Leino 2001):
    If a Houdini run from `cands` reaches `res` where no candidate fails initiation
    or consecution (a fixpoint), then `res` is BOTH inductive AND contains every
    inductive subset `sub ⊆ cands` (hence `conjOf res` is the unique strongest
    inductive invariant expressible as a subset of `cands`). -/
theorem houdini_fixpoint_greatest {Init : S → Prop} {Trans : S → S → Prop}
    {cands res : List (S → Prop)}
    (hrun : HoudiniRun Init Trans cands res)
    (hFixInit : ∀ p ∈ res, ∀ s, Init s → p s)
    (hFixStep : ∀ p ∈ res, ∀ s s', conjOf res s → Trans s s' → p s') :
    IsInductive Init Trans (conjOf res) ∧
    (∀ sub, SubListMem sub cands → IsInductive Init Trans (conjOf sub) →
      SubListMem sub res ∧ ∀ s, conjOf res s → conjOf sub s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hInit p hp
    exact hFixInit p hp s hInit
  · intro s s' hconj ht p hp
    exact hFixStep p hp s s' hconj ht
  · intro sub hmem hsub
    have hsub_res := houdini_run_preserves_inductive hrun hmem hsub
    exact ⟨hsub_res, fun s hr => conjOf_antitone hsub_res hr⟩

/-- Termination bound: any Houdini step strictly decreases candidate count,
    so a run of `n` steps requires `n ≤ cands.length`. -/
inductive HoudiniStepsN (Init : S → Prop) (Trans : S → S → Prop) :
    Nat → List (S → Prop) → List (S → Prop) → Prop where
  | zero (cs : List (S → Prop)) : HoudiniStepsN Init Trans 0 cs cs
  | succ {n : Nat} {cs1 cs2 cs3 : List (S → Prop)} :
      HoudiniStep Init Trans cs1 cs2 →
      HoudiniStepsN Init Trans n cs2 cs3 →
      HoudiniStepsN Init Trans (n + 1) cs1 cs3

theorem houdini_steps_le_length {Init : S → Prop} {Trans : S → S → Prop} :
    ∀ {n : Nat} {cs1 cs2 : List (S → Prop)},
      HoudiniStepsN Init Trans n cs1 cs2 → n + cs2.length ≤ cs1.length
  | 0, cs, _, .zero _ => by omega
  | n + 1, cs1, cs3, .succ hst hrest => by
      have ih := houdini_steps_le_length hrest
      cases hst with
      | dropInit _ _ _ _ hlen => omega
      | dropStep _ _ _ _ hlen => omega

end General

end SML.C.Houdini

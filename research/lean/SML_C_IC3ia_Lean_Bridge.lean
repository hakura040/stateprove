/-
C-147 (第 13 期・項目 1、OP-132 の続き): IC3ia の不変式を Lean の証明書として読む時の、生成された証明の骨組み。
生成器（math/tests/c-ic3ia-lean-cert.cjs）が lean-gen の `step` の上に出す証明は、モデルごとに次の 3 つの形を当てはめる。
ここではその形を、モデルに依らない抽象的な定理として示す。

1. 燃料つきのループ（lean-gen の `advanceLoop`：期限の来たタイマーを 1 つずつ発火し、無くなれば時刻を目標に進める）。
   ループの中の状態の不変式 J（IC3ia の不変式を phase = ADVANCE、micro = k、target = tg で読んだ物）が
   発火で保たれ（`fire`）、終わりの一歩で外の不変式 Inv に移る（`finish`）なら、ループの結果は Inv に入る（`loop_inv`）。
2. 同じループで、発火ごとに microstep の数 k が 1 増え、J の下で k ≤ B なら、燃料が B + 1 − k 以上あれば
   燃料切れ（none）にならない（`loop_noerr`）。lean-gen は燃料 1001、B = 1000（limits.microsteps）。
3. 公開の操作ごとに Inv が保たれ（`step_ok`）、初期状態が Inv に入る（`init_ok`）なら、許された入力で到達できる
   状態は全部 Inv に入り（`inv_reach`）、各操作がエラーにならない事（`noerr_ok`）が到達可能な全状態に広がる（`no_error`）。

どれも既知の手法の当てはめ（帰納的不変式による安全性の証明、Floyd 1967 / Manna–Pnueli；燃料の下界は順位関数）。
変更と同じ AI が書いて流した（独立した確かめではない）。Windows では流していない。
-/

namespace SML_C_IC3ia_Lean_Bridge

/-! ## 1, 2: 燃料つきのループ -/

section Loop
variable {S : Type} {Out : Type}

/-- 燃料つきのループの一般形：`next s k` が `none` なら終わり（`finish s` が結果、`none` は不変条件の違反など）、
`some (some (s', k'))` なら続け、`some none` か外の `none` はエラー。lean-gen の `advanceLoop` はこの形
（`next` が `due` と `rT_j`、`finish` が時刻を目標に進めて `invOk`）。 -/
def loop (next : S → Nat → Option (Option (Option (S × Nat)))) (finish : S → Nat → Option Out) :
    Nat → S → Nat → Option Out
  | 0, _, _ => none
  | n + 1, s, k =>
    match next s k with
    | none => none
    | some none => finish s k
    | some (some none) => none
    | some (some (some (s', k'))) => loop next finish n s' k'

/-- ループの不変式：J が発火で保たれ、終わりで Inv に移るなら、結果は Inv に入る。 -/
theorem loop_inv (next : S → Nat → Option (Option (Option (S × Nat)))) (finish : S → Nat → Option Out)
    (J : S → Nat → Prop) (Inv : Out → Prop)
    (fire : ∀ s k s' k', J s k → next s k = some (some (some (s', k'))) → J s' k')
    (fin : ∀ s k o, J s k → next s k = some none → finish s k = some o → Inv o) :
    ∀ n s k o, J s k → loop next finish n s k = some o → Inv o := by
  intro n
  induction n with
  | zero => intro s k o _ h; simp [loop] at h
  | succ n ih =>
    intro s k o hj h
    unfold loop at h
    split at h
    · simp at h
    · exact fin s k o hj ‹_› h
    · simp at h
    · exact ih _ _ o (fire s k _ _ hj ‹_›) h

/-- 燃料の下界：発火ごとに k が 1 増え、J の下で k ≤ B、発火も終わりもエラーにならないなら、
燃料が B + 1 − k 以上あればループはエラーにならない。 -/
theorem loop_noerr (next : S → Nat → Option (Option (Option (S × Nat)))) (finish : S → Nat → Option Out)
    (J : S → Nat → Prop) (B : Nat)
    (bound : ∀ s k, J s k → k ≤ B)
    (fire : ∀ s k s' k', J s k → next s k = some (some (some (s', k'))) → J s' k' ∧ k' = k + 1)
    (fireOk : ∀ s k, J s k → next s k ≠ none ∧ next s k ≠ some (some none))
    (finOk : ∀ s k, J s k → next s k = some none → finish s k ≠ none) :
    ∀ n s k, J s k → B + 1 ≤ k + n → loop next finish n s k ≠ none := by
  intro n
  induction n with
  | zero => intro s k hj hk _; have := bound s k hj; omega
  | succ n ih =>
    intro s k hj hk h
    unfold loop at h
    split at h
    · exact (fireOk s k hj).1 ‹_›
    · exact finOk s k hj ‹_› h
    · exact (fireOk s k hj).2 ‹_›
    · obtain ⟨hj', hk'⟩ := fire s k _ _ hj ‹_›
      exact ih _ _ hj' (by omega) h

end Loop

/-! ## 3: 公開の操作から到達可能性へ -/

section Reach
variable {S Ev I : Type}

/-- 許された入力（`InitAdmitted`）で始まり、許された操作（`Admitted`）で進んで到達できる状態。
lean-gen の `Reachable` に、入力の定義域（宣言の無い入力は ±(2^53 − 1)、期間は 0 … 2^53 − 1、
`advance d` は 0 ≤ d かつ time + d ≤ 2^53 − 1）を足した物。 -/
inductive ReachableAdmitted (initWith : I → Option S) (InitAdmitted : I → Prop)
    (step : S → Ev → Option S) (Admitted : S → Ev → Prop) : S → Prop where
  | init {s : S} {i : I} : InitAdmitted i → initWith i = some s → ReachableAdmitted initWith InitAdmitted step Admitted s
  | step {s s' : S} {e : Ev} : ReachableAdmitted initWith InitAdmitted step Admitted s → Admitted s e → step s e = some s' →
      ReachableAdmitted initWith InitAdmitted step Admitted s'

theorem inv_reach (initWith : I → Option S) (InitAdmitted : I → Prop) (step : S → Ev → Option S)
    (Admitted : S → Ev → Prop) (Inv : S → Prop)
    (init_ok : ∀ i, InitAdmitted i → ∃ s, initWith i = some s ∧ Inv s)
    (step_ok : ∀ s s' e, Admitted s e → Inv s → step s e = some s' → Inv s') :
    ∀ s, ReachableAdmitted initWith InitAdmitted step Admitted s → Inv s := by
  intro s r
  induction r with
  | init hadm h =>
    obtain ⟨_, h2, hi⟩ := init_ok _ hadm
    rw [h] at h2; cases h2; exact hi
  | step _ hadm h ih => exact step_ok _ _ _ hadm ih h

/-- エラーの有無は `stepR`（外の none がエラー、内の none が拒否）で読む。Inv の下でエラーにならなければ、
到達可能な全状態でエラーにならない。 -/
theorem no_error (initWith : I → Option S) (InitAdmitted : I → Prop) (step : S → Ev → Option S)
    (stepR : S → Ev → Option (Option S)) (Admitted : S → Ev → Prop) (Inv : S → Prop)
    (init_ok : ∀ i, InitAdmitted i → ∃ s, initWith i = some s ∧ Inv s)
    (step_ok : ∀ s s' e, Admitted s e → Inv s → step s e = some s' → Inv s')
    (noerr_ok : ∀ s e, Admitted s e → Inv s → stepR s e ≠ none) :
    ∀ s, ReachableAdmitted initWith InitAdmitted step Admitted s → ∀ e, Admitted s e → stepR s e ≠ none :=
  fun s r e hadm => noerr_ok s e hadm (inv_reach initWith InitAdmitted step Admitted Inv init_ok step_ok s r)

end Reach

/-! ## 例：燃料が足りないとエラーになる（`loop_noerr` の燃料の条件は外せない） -/

/-- 毎回 k を 1 増やして発火し、k = 3 で終わるループ。燃料 3 で k = 0 から始めると終わりに届かない。 -/
def tick (s : Unit) (k : Nat) : Option (Option (Option (Unit × Nat))) :=
  if k < 3 then some (some (some (s, k + 1))) else some none

theorem short_fuel : loop tick (fun _ k => some k) 3 () 0 = none := by decide
theorem enough_fuel : loop tick (fun _ k => some k) 4 () 0 = some 3 := by decide

theorem tick_noerr : ∀ n k, k ≤ 3 → 4 ≤ k + n → loop tick (fun _ k => some k) n () k ≠ none :=
  fun n k hk hn => loop_noerr tick (fun _ k => some k) (fun _ k => k ≤ 3) 3 (fun _ _ h => h)
    (fun s k s' k' hj h => by
      unfold tick at h; split at h <;> simp_all; omega)
    (fun s k _ => by unfold tick; split <;> simp)
    (fun _ _ _ _ => by simp) n () k hk hn

end SML_C_IC3ia_Lean_Bridge

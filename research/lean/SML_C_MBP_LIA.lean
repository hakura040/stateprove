import Std.Tactic

/-!
# SML_C_MBP_LIA.lean (C-143, 第 11 期・項目 3)

整数（LIA）の model に基づく射影：剰余の場合分けを model で選ぶ物（model に基づく Cooper の消去。Bjørner–Janota 2015
"Playing with Quantified Satisfaction" §4、Komuravelli–Gurfinkel–Chaki 2014）の正しさと、結果の割り切れの制約が IC3ia の
合同（`ic3ia.cjs congText`：x = x0 + g·q、q は新しい整数）と同じ形で持てる事。

1. 係数を ±1 に（`norm_iff`、`lift_iff`）：x の係数 a ≠ 0 が全部 L を割る時、y = L·x と置くと、`a·x + r ≤ c` は
   a > 0 なら y ≤ (L/a)(c − r)、a < 0 なら (L/(−a))(r − c) ≤ y。∃x. φ ⇔ ∃y. L ∣ y ∧ φ′(y)。
   整数の `<` は `≤ c − 1`（製品の `literalConstraint` の整数の原子と同じ）。
2. y の制約：下界 β ≤ y、上界 y ≤ β、割り切れ d ∣ y + s（d > 0）、y を含まない制約。D は d の公倍数（L を含む）。
3. MBP（`mbp`）：model M で、下界のうち M での値が一番大きい物 i と、剰余 r = (M(y) − β_i(M)) mod D を選び、y := β_i + r を代入する。
   下界が無ければ r = M(y) mod D で、y を含まない制約と d ∣ r + s だけ（y → −∞ の向きに D ずつ）。

主な定理：
* `mbp_model`（(a) model を含む）：M ⊨ φ なら、M で選んだ (i, r) の MBP が M で成り立つ。
* `mbp_under`（(b) 下近似）：どの (i, r)・(none, r) でも、MBP を満たす v には、φ を満たす整数 y がある。
* 結果が y の値に依らない事：y の値は `ICon.at` に別に渡し、v は他の変数だけなので、形から明らか。
* `normalize`：係数を ±1 にしても ∃x. φ は変わらない（L ∣ y を足す）。
* `mbp_cover`：∃y. φ を満たす v は、0 ≤ r < D と φ の下界（か none）の有限個の選び方のどれかの MBP を満たす。
* `dvd_iff_cong`：結果の割り切れ d ∣ t + r は、IC3ia の合同と同じ形 t = x0 + d·q（x0 = −r、q は新しい整数）。
* `cong_residue`：その x0 は 0 ≤ x0 < d の代表に替えられる（`congruences` の x0 の様に、値ではなく剰余で持てる）。
-/

set_option linter.unusedSectionVars false

namespace SML.C.MBPLIA

open Classical

variable {V : Type}

/-! ## 1. 係数を ±1 に -/

/-- `a·x + r ≤ c`（整数）。 -/
structure LCon (V : Type) where
  a : Int
  r : (V → Int) → Int
  c : Int

/-- x の値 t での `a·t + r ≤ c`。 -/
def LCon.holdsAt (l : LCon V) (t : Int) (v : V → Int) : Prop := l.a * t + l.r v ≤ l.c

theorem mul_le_mul_iff_pos {m a b : Int} (hm : 0 < m) : m * a ≤ m * b ↔ a ≤ b := by
  constructor
  · intro h; exact Classical.byContradiction (fun h' => by
      have := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge h') hm; omega)
  · intro h; exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)

/-- 上界：a > 0、a·m = L。 -/
theorem norm_upper {a m L t r c : Int} (hm : 0 < m) (hL : a * m = L) :
    a * t + r ≤ c ↔ L * t ≤ m * (c - r) := by
  rw [← mul_le_mul_iff_pos hm]
  have : m * (a * t + r) = L * t + m * r := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm m a, hL]
  rw [this, Int.mul_sub]; omega

/-- 下界：a < 0、(−a)·m = L。 -/
theorem norm_lower {a m L t r c : Int} (hm : 0 < m) (hL : -a * m = L) :
    a * t + r ≤ c ↔ m * (r - c) ≤ L * t := by
  rw [← mul_le_mul_iff_pos hm]
  have : m * (a * t + r) = -(L * t) + m * r := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm m a, ← hL, Int.neg_mul, Int.neg_mul, Int.neg_neg]
  rw [this, Int.mul_sub]; omega

/-- y = L·x と置く：∃x. P(L·x) ⇔ ∃y. L ∣ y ∧ P(y)。 -/
theorem lift_iff (L : Int) (P : Int → Prop) : (∃ t, P (L * t)) ↔ ∃ y, L ∣ y ∧ P y := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨L * t, Int.dvd_mul_right L t, ht⟩
  · rintro ⟨y, ⟨t, rfl⟩, hy⟩; exact ⟨t, hy⟩

/-! ## 2. y の制約 -/

inductive Kind where
  | upper
  | lower
  | dvd
  | free
  deriving DecidableEq

/-- 下界 β ≤ y、上界 y ≤ β、割り切れ d ∣ y + β（β を s に使う）、y を含まない rest。 -/
structure ICon (V : Type) where
  kind : Kind
  β : (V → Int) → Int
  d : Int
  rest : (V → Int) → Prop

/-- y の値 k を入れた時の制約。 -/
def ICon.at (c : ICon V) (k : Int) (v : V → Int) : Prop :=
  match c.kind with
  | .upper => k ≤ c.β v
  | .lower => c.β v ≤ k
  | .dvd => c.d ∣ k + c.β v
  | .free => c.rest v

/-- 係数を ±1 にした制約。 -/
noncomputable def LCon.toI (L : Int) (l : LCon V) : ICon V :=
  if 0 < l.a then ⟨.upper, fun v => (L / l.a) * (l.c - l.r v), 1, fun _ => True⟩
  else if l.a < 0 then ⟨.lower, fun v => (L / -l.a) * (l.r v - l.c), 1, fun _ => True⟩
  else ⟨.free, fun _ => 0, 1, fun v => l.r v ≤ l.c⟩

theorem toI_iff (L : Int) (hL : 0 < L) (l : LCon V) (hdiv : l.a ∣ L) (v : V → Int) (t : Int) :
    l.holdsAt t v ↔ (l.toI L).at (L * t) v := by
  unfold LCon.toI LCon.holdsAt
  by_cases hp : 0 < l.a
  · simp only [hp, if_true, ICon.at]
    have hm : 0 < L / l.a := Int.ediv_pos_of_pos_of_dvd hL (Int.le_of_lt hp) hdiv
    exact norm_upper hm (Int.mul_ediv_cancel' hdiv)
  · by_cases hn : l.a < 0
    · simp only [hp, hn, if_true, if_false, ICon.at]
      have hd' : -l.a ∣ L := (Int.neg_dvd).2 hdiv
      have hm : 0 < L / -l.a := Int.ediv_pos_of_pos_of_dvd hL (by omega) hd'
      exact norm_lower hm (Int.mul_ediv_cancel' hd')
    · have h0 : l.a = 0 := by omega
      simp only [hp, hn, if_false, ICon.at]
      rw [h0, Int.zero_mul, Int.zero_add]

/-- ∃x. φ(x) ⇔ ∃y. L ∣ y ∧ φ′(y)（x の係数が全部 L を割る時）。 -/
theorem normalize (L : Int) (hL : 0 < L) (φ : List (LCon V)) (hdiv : ∀ l ∈ φ, l.a ∣ L) (v : V → Int) :
    (∃ t, ∀ l ∈ φ, l.holdsAt t v) ↔
      ∃ y, L ∣ y ∧ ∀ c ∈ φ.map (LCon.toI L), c.at y v := by
  rw [← lift_iff L (fun y => ∀ c ∈ φ.map (LCon.toI L), c.at y v)]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun c hc => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact (toI_iff L hL l (hdiv l hl) v t).1 (ht l hl)
  · rintro ⟨t, ht⟩
    exact ⟨t, fun l hl => (toI_iff L hL l (hdiv l hl) v t).2 (ht _ (List.mem_map.mpr ⟨l, hl, rfl⟩))⟩

/-! ## 3. MBP（剰余を model で選ぶ）

ここからは y の値を別に渡す（`ICon.at c k v`：k が y、v は他の変数）。だから結果が y に依らない事は形から明らか。 -/

/-- y の値 k で φ が成り立つ。 -/
def SatAt (φ : List (ICon V)) (k : Int) (v : V → Int) : Prop := ∀ c ∈ φ, c.at k v

/-- D は割り切れの d の正の公倍数。 -/
def Modulus (φ : List (ICon V)) (D : Int) : Prop := 0 < D ∧ ∀ c ∈ φ, c.kind = .dvd → c.d ∣ D

/-- 選んだ下界 i と剰余 r での MBP：y := β_i + r の代入。下界が無ければ（none）y を含まない制約と d ∣ r + s だけ。 -/
def mbp (φ : List (ICon V)) : Option (ICon V) → Int → (V → Int) → Prop
  | some i, r, v => SatAt φ (i.β v + r) v
  | none, r, v => ∀ c ∈ φ, (c.kind = .free → c.rest v) ∧ (c.kind = .dvd → c.d ∣ r + c.β v)

/-- model (M, yM) での選び方：一番大きい下界と r = (yM − β_i(M)) mod D。下界が無ければ r = yM mod D。 -/
def Choice (φ : List (ICon V)) (D : Int) (M : V → Int) (yM : Int) : Option (ICon V) → Int → Prop
  | some i, r => i ∈ φ ∧ i.kind = .lower ∧ (∀ j ∈ φ, j.kind = .lower → j.β M ≤ i.β M) ∧ r = (yM - i.β M) % D
  | none, r => (∀ j ∈ φ, j.kind ≠ .lower) ∧ r = yM % D

theorem dvd_shift {d D a b q : Int} (hdD : d ∣ D) (ha : d ∣ a) (e : b = a - D * q) : d ∣ b := by
  rw [e]; exact Int.dvd_sub ha (Int.dvd_trans hdD (Int.dvd_mul_right D q))

/-- (a) model を含む。 -/
theorem mbp_model (φ : List (ICon V)) (D : Int) (hD : Modulus φ D) (M : V → Int) (yM : Int)
    (hM : SatAt φ yM M) : ∀ o r, Choice φ D M yM o r → mbp φ o r M := by
  intro o r ho
  cases o with
  | some i =>
    obtain ⟨hi, hik, hmax, hr⟩ := ho
    have hiM : i.β M ≤ yM := by have := hM i hi; simp only [ICon.at, hik] at this; exact this
    have split := Int.emod_add_ediv (yM - i.β M) D
    have q0 : 0 ≤ (yM - i.β M) / D := Int.ediv_nonneg (by omega) (Int.le_of_lt hD.1)
    have Dq : 0 ≤ D * ((yM - i.β M) / D) := Int.mul_nonneg (Int.le_of_lt hD.1) q0
    have r0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (by have := hD.1; omega)
    rw [← hr] at split
    intro c hc
    have hcM := hM c hc
    unfold ICon.at at hcM ⊢
    split
    · next hk => rw [hk] at hcM; simp only at hcM; omega
    · next hk => have := hmax c hc hk; omega
    · next hk =>
      rw [hk] at hcM; simp only at hcM
      exact dvd_shift (q := (yM - i.β M) / D) (hD.2 c hc hk) hcM (by omega)
    · next hk => rw [hk] at hcM; exact hcM
  | none =>
    obtain ⟨_, hr⟩ := ho
    have split := Int.emod_add_ediv yM D
    rw [← hr] at split
    intro c hc
    have hcM := hM c hc
    refine ⟨fun hk => by simp only [ICon.at, hk] at hcM; exact hcM, fun hk => ?_⟩
    simp only [ICon.at, hk] at hcM
    exact dvd_shift (q := yM / D) (hD.2 c hc hk) hcM (by omega)

theorem le_mul_self {D n : Int} (hD : 1 ≤ D) (hn : 0 ≤ n) : n ≤ D * n := by
  have : 0 ≤ (D - 1) * n := Int.mul_nonneg (by omega) hn
  rw [Int.sub_mul, Int.one_mul] at this; omega

theorem exists_min {α : Type} (f : α → Int) (P : α → Prop) :
    ∀ l : List α, (∃ a ∈ l, P a) → ∃ a ∈ l, P a ∧ ∀ b ∈ l, P b → f a ≤ f b
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: as, h => by
    by_cases hr : ∃ b ∈ as, P b
    · obtain ⟨m, hm, hPm, hmin⟩ := exists_min f P as hr
      by_cases ha : P a ∧ f a ≤ f m
      · refine ⟨a, by simp, ha.1, fun b hb hPb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Int.le_refl _
        · exact Int.le_trans ha.2 (hmin b hb' hPb)
      · refine ⟨m, by simp [hm], hPm, fun b hb hPb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · have : ¬(f b ≤ f m) := fun h' => ha ⟨hPb, h'⟩
          omega
        · exact hmin b hb' hPb
    · obtain ⟨b, hb, hPb⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb'
      · refine ⟨b, by simp, hPb, fun c hc hPc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Int.le_refl _
        · exact absurd ⟨c, hc', hPc⟩ hr
      · exact absurd ⟨b, hb', hPb⟩ hr

/-- (b) 下近似：MBP を満たす v には φ を満たす整数 y がある。some i なら y = β_i + r、none なら r から D ずつ下げた値。 -/
theorem mbp_under (φ : List (ICon V)) (D : Int) (hD : Modulus φ D) (o : Option (ICon V)) (r : Int)
    (hnone : o = none → ∀ j ∈ φ, j.kind ≠ .lower) (v : V → Int) (hv : mbp φ o r v) : ∃ k, SatAt φ k v := by
  cases o with
  | some i => exact ⟨i.β v + r, hv⟩
  | none =>
    have nolow := hnone rfl
    -- a value r − D·n below every upper bound
    have go : ∀ n, 0 ≤ n → (∀ u ∈ φ, u.kind = .upper → r - D * n ≤ u.β v) → ∃ k, SatAt φ k v := by
      intro n hn hup
      refine ⟨r - D * n, fun c hc => ?_⟩
      unfold ICon.at; split
      · next hk => exact hup c hc hk
      · next hk => exact absurd hk (nolow c hc)
      · next hk => exact dvd_shift (q := n) (hD.2 c hc hk) ((hv c hc).2 hk) (by omega)
      · next hk => exact (hv c hc).1 hk
    by_cases hu : ∃ u ∈ φ, u.kind = .upper
    · obtain ⟨m, hm, hmk, hmin⟩ := exists_min (fun u => u.β v) (fun u => u.kind = .upper) φ hu
      by_cases hrm : 0 ≤ r - m.β v
      · have := le_mul_self (D := D) (by have := hD.1; omega) hrm
        exact go (r - m.β v) hrm (fun u hu' huk => by have := hmin u hu' huk; omega)
      · exact go 0 (Int.le_refl 0) (fun u hu' huk => by have := hmin u hu' huk; rw [Int.mul_zero]; omega)
    · exact go 0 (Int.le_refl 0) (fun u hu' huk => absurd ⟨u, hu', huk⟩ hu)

theorem exists_max {α : Type} (f : α → Int) (P : α → Prop) (l : List α) (h : ∃ a ∈ l, P a) :
    ∃ a ∈ l, P a ∧ ∀ b ∈ l, P b → f b ≤ f a := by
  obtain ⟨a, ha, hPa, hmin⟩ := exists_min (fun a => -f a) P l h
  exact ⟨a, ha, hPa, fun b hb hPb => by have := hmin b hb hPb; simp only at this; omega⟩

/-- 選び方はいつもある。 -/
theorem exists_choice (φ : List (ICon V)) (D : Int) (M : V → Int) (yM : Int) : ∃ o r, Choice φ D M yM o r := by
  by_cases h : ∃ j ∈ φ, j.kind = .lower
  · obtain ⟨m, hm, hmk, hmax⟩ := exists_max (fun j => j.β M) (fun j => j.kind = .lower) φ h
    exact ⟨some m, _, hm, hmk, hmax, rfl⟩
  · exact ⟨none, _, fun j hj hk => h ⟨j, hj, hk⟩, rfl⟩

/-- 有限の被覆：∃y. φ ⇔ 0 ≤ r < D と φ の下界（下界が無ければ none）の、どれかの選び方の MBP。 -/
theorem mbp_cover (φ : List (ICon V)) (D : Int) (hD : Modulus φ D) (v : V → Int) :
    (∃ k, SatAt φ k v) ↔
      ∃ o r, (o = none ∨ ∃ i ∈ φ, o = some i ∧ i.kind = .lower) ∧ (o = none → ∀ j ∈ φ, j.kind ≠ .lower) ∧
        0 ≤ r ∧ r < D ∧ mbp φ o r v := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨o, r, ho⟩ := exists_choice φ D v k
    have hm := mbp_model φ D hD v k hk o r ho
    cases o with
    | some i =>
      obtain ⟨hi, hik, _, hr⟩ := ho
      refine ⟨some i, r, Or.inr ⟨i, hi, rfl, hik⟩, (by intro h; cases h), ?_, ?_, hm⟩
      · rw [hr]; exact Int.emod_nonneg _ (by have := hD.1; omega)
      · rw [hr]; exact Int.emod_lt_of_pos _ hD.1
    | none =>
      obtain ⟨hn, hr⟩ := ho
      refine ⟨none, r, Or.inl rfl, fun _ => hn, ?_, ?_, hm⟩
      · rw [hr]; exact Int.emod_nonneg _ (by have := hD.1; omega)
      · rw [hr]; exact Int.emod_lt_of_pos _ hD.1
  · rintro ⟨o, r, _, hn, _, _, hm⟩
    exact mbp_under φ D hD o r hn v hm

/-! ## 4. IC3ia の合同の形 -/

/-- 結果の割り切れ d ∣ t + r は t = x0 + d·q（x0 = −r、q は新しい整数）：`ic3ia.cjs congText` と同じ形。 -/
theorem dvd_iff_cong (d t r : Int) : d ∣ t + r ↔ ∃ q, t = -r + d * q := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by omega⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by omega⟩

/-- x0 は 0 ≤ x0 < d の代表に替えられる。 -/
theorem cong_residue (d t x0 : Int) (hd : 0 < d) :
    (∃ q, t = x0 + d * q) ↔ (∃ q, t = x0 % d + d * q) ∧ 0 ≤ x0 % d ∧ x0 % d < d := by
  have split := Int.emod_add_ediv x0 d
  have h0 := Int.emod_nonneg x0 (b := d) (by omega)
  have h1 := Int.emod_lt_of_pos x0 hd
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨⟨q + x0 / d, ?_⟩, h0, h1⟩
    rw [Int.mul_add]; omega
  · rintro ⟨⟨q, hq⟩, _, _⟩
    refine ⟨q - x0 / d, ?_⟩
    rw [Int.mul_sub]; omega

/-- 合同のままの制約（IC3ia の `cong`：x − x0 が g の倍数）は、割り切れの制約 g ∣ y + (−x0) と同じ。だから IC3ia の合同を
MBP の入力の φ に入れても、出力の割り切れを合同として補題に戻しても、形を変えずに持てる。 -/
theorem cong_as_dvd (g y x0 : Int) : (∃ q, y = x0 + g * q) ↔ g ∣ y + -x0 := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by omega⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by omega⟩

end SML.C.MBPLIA

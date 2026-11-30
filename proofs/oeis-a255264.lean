import OMAStatements.S_oeis_a255264
-- Uses note #546624

/-! The two lists are matched by their dyadic index blocks. The automaton counts come from a decomposition into the old central diamond and three active wedges at each outward seed. -/

namespace A255264
open OMA.S_oeis_a255264

/- The dyadic Ulam-Warburton geometry below adapts the proof of A272586 within this repository. -/

/-! ### Section 1: Ulam-Warburton automaton and basic properties -/

def uwNbrs (f : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (f (x + 1) y).toNat + (f (x - 1) y).toNat + (f x (y + 1)).toNat + (f x (y - 1)).toNat

def U : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => U t x y || decide (uwNbrs (U t) x y = 1)

lemma uwNbrs_congr {f g : ℤ → ℤ → Bool} {x y : ℤ}
    (h1 : f (x + 1) y = g (x + 1) y) (h2 : f (x - 1) y = g (x - 1) y)
    (h3 : f x (y + 1) = g x (y + 1)) (h4 : f x (y - 1) = g x (y - 1)) :
    uwNbrs f x y = uwNbrs g x y := by
  simp only [uwNbrs, h1, h2, h3, h4]

lemma uwNbrs_mono (f g : ℤ → ℤ → Bool) (h : ∀ x y, f x y = true → g x y = true) (x y : ℤ) :
    uwNbrs f x y ≤ uwNbrs g x y := by
  have hle : ∀ a b, (f a b).toNat ≤ (g a b).toNat := fun a b => by
    cases hfab : f a b
    · simp
    · simp [h a b hfab]
  unfold uwNbrs
  linarith [hle (x + 1) y, hle (x - 1) y, hle x (y + 1), hle x (y - 1)]

lemma U_neg_x : ∀ t x y, U t (-x) y = U t x y
  | 0, x, y => by simp [U]
  | t + 1, x, y => by
    simp only [U, U_neg_x t]
    congr 1
    have hnbr : uwNbrs (U t) (-x) y = uwNbrs (U t) x y := by
      unfold uwNbrs
      have h1 : -x + 1 = -(x - 1) := by ring
      have h2 : -x - 1 = -(x + 1) := by ring
      rw [h1, h2, U_neg_x t (x - 1) y, U_neg_x t (x + 1) y, U_neg_x t x (y + 1), U_neg_x t x (y - 1)]
      omega
    rw [hnbr]

lemma U_neg_y : ∀ t x y, U t x (-y) = U t x y
  | 0, x, y => by simp [U]
  | t + 1, x, y => by
    simp only [U, U_neg_y t]
    congr 1
    have hnbr : uwNbrs (U t) x (-y) = uwNbrs (U t) x y := by
      unfold uwNbrs
      have h1 : -y + 1 = -(y - 1) := by ring
      have h2 : -y - 1 = -(y + 1) := by ring
      rw [h1, h2, U_neg_y t (x + 1) y, U_neg_y t (x - 1) y, U_neg_y t x (y - 1), U_neg_y t x (y + 1)]
      omega
    rw [hnbr]

lemma U_swap : ∀ t x y, U t y x = U t x y
  | 0, x, y => by simp [U, and_comm]
  | t + 1, x, y => by
    simp only [U, U_swap t]
    congr 1
    have hnbr : uwNbrs (U t) y x = uwNbrs (U t) x y := by
      unfold uwNbrs
      rw [U_swap t (y + 1) x, U_swap t (y - 1) x, U_swap t y (x + 1), U_swap t y (x - 1)]
      omega
    rw [hnbr]

lemma U_natAbs (t : ℕ) (x y : ℤ) : U t (x.natAbs : ℤ) (y.natAbs : ℤ) = U t x y := by
  have hx : ∀ z : ℤ, U t (z.natAbs : ℤ) y = U t z y := fun z => by
    rcases Int.natAbs_eq z with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [U_neg_x]
  have hy : ∀ z w : ℤ, U t z (w.natAbs : ℤ) = U t z w := fun z w => by
    rcases Int.natAbs_eq w with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [U_neg_y]
  rw [hy, hx]

lemma U_mono {t : ℕ} {x y : ℤ} (h : U t x y = true) : U (t + 1) x y = true := by
  simp [U, h]

lemma U_mono_le {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {x y : ℤ} (h : U t₁ x y = true) : U t₂ x y = true := by
  induction ht with
  | refl => exact h
  | step _ ih => exact U_mono ih

lemma U_zero_zero (t : ℕ) : U t 0 0 = true := by
  induction t with
  | zero => simp [U]
  | succ t ih => exact U_mono ih

lemma U_one_iff (x y : ℤ) : U 1 x y = decide (x.natAbs + y.natAbs ≤ 1) := by
  simp only [U, uwNbrs]
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩; decide
  · by_cases h1 : (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have ha : ¬(x.natAbs + y.natAbs ≤ 1) := by omega
      have hb1 : ¬(x + 1 = 0 ∧ y = 0) := by omega
      have hb2 : ¬(x - 1 = 0 ∧ y = 0) := by omega
      have hb3 : ¬(x = 0 ∧ y + 1 = 0) := by omega
      have hb4 : ¬(x = 0 ∧ y - 1 = 0) := by omega
      simp [h0, ha, hb1, hb2, hb3, hb4]

lemma U_zero_one {t : ℕ} (ht : 1 ≤ t) : U t 0 1 = true := by
  exact U_mono_le ht (by rw [U_one_iff]; decide)

lemma U_diag_false : ∀ t x, x ≠ 0 → U t x x = false
  | 0, x, hx => by simp [U, hx]
  | t + 1, x, hx => by
    simp only [U, U_diag_false t x hx, Bool.false_or, decide_eq_false_iff_not]
    unfold uwNbrs
    rw [U_swap t x (x + 1), U_swap t x (x - 1)]
    omega

lemma U_abs_eq_false (t : ℕ) {x y : ℤ} (hx : x ≠ 0) (heq : x.natAbs = y.natAbs) :
    U t x y = false := by
  rw [← U_natAbs, ← heq]
  exact U_diag_false t (x.natAbs : ℤ) (by omega)

lemma U_support : ∀ t x y, U t x y = true → x.natAbs + y.natAbs ≤ t
  | 0, x, y, h => by
    simp only [U, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | t + 1, x, y, h => by
    simp only [U, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Nat.le_succ_of_le (U_support t x y h)
    · unfold uwNbrs at h
      by_cases h1 : U t (x + 1) y = true
      · have := U_support t (x + 1) y h1; omega
      · by_cases h2 : U t (x - 1) y = true
        · have := U_support t (x - 1) y h2; omega
        · by_cases h3 : U t x (y + 1) = true
          · have := U_support t x (y + 1) h3; omega
          · by_cases h4 : U t x (y - 1) = true
            · have := U_support t x (y - 1) h4; omega
            · simp only [Bool.not_eq_true] at h1 h2 h3 h4
              simp [h1, h2, h3, h4] at h

/-! ### Section 2: Doubling theorem for U(2^m) -/

def UWInv (p : ℕ) : Prop :=
  (∀ u v : ℤ, u.natAbs + v.natAbs = p →
    (U p u v = true ↔ (u = p ∧ v = 0) ∨ (u = -p ∧ v = 0) ∨ (u = 0 ∧ v = p) ∨ (u = 0 ∧ v = -p))) ∧
  (∀ u v : ℤ, u.natAbs + v.natAbs ≤ p → U p u v = false → 2 ≤ uwNbrs (U p) u v)

lemma uw_tip_pred {p : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) : U p 0 ((p : ℤ) - 1) = true := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have htip : U (q + 1) 0 (q + 1 : ℕ) = true := by
    rw [hinv.1 0 (q + 1 : ℕ) (by omega)]
    right; right; left; exact ⟨rfl, by push_cast; ring⟩
  have hnot : U q 0 (q + 1 : ℕ) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    have := U_support q 0 (q + 1 : ℕ) h
    omega
  simp only [U, hnot, Bool.false_or, decide_eq_true_eq] at htip
  have h1 : U q (0 + 1) (q + 1 : ℕ) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q (0 + 1) (q + 1 : ℕ) h; omega
  have h2 : U q (0 - 1) (q + 1 : ℕ) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q (0 - 1) (q + 1 : ℕ) h; omega
  have h3 : U q 0 ((q + 1 : ℕ) + 1) = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    have := U_support q 0 ((q + 1 : ℕ) + 1) h; omega
  unfold uwNbrs at htip
  rw [h1, h2, h3] at htip
  have h4 : U q 0 (q : ℤ) = true := by
    cases hval : U q 0 (q : ℤ)
    · have hsub : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by push_cast; ring
      rw [hsub, hval] at htip
      simp at htip
    · rfl
  rw [show ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) by push_cast; ring]
  exact U_mono h4

def uwDouble (p s : ℕ) (u v : ℤ) : Bool :=
  if u.natAbs + v.natAbs ≤ p then U p u v
  else if (v.natAbs : ℤ) < u then U s (u - p) v
  else if (v.natAbs : ℤ) < -u then U s (u + p) v
  else if (u.natAbs : ℤ) < v then U s u (v - p)
  else if (u.natAbs : ℤ) < -v then U s u (v + p)
  else false

lemma uwDouble_neg_x (p s : ℕ) (u v : ℤ) : uwDouble p s (-u) v = uwDouble p s u v := by
  unfold uwDouble
  simp only [Int.natAbs_neg, neg_neg]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_neg_x p u v
  · rw [show -u - (p : ℤ) = -(u + p) by ring, U_neg_x]
  · rw [show -u + (p : ℤ) = -(u - p) by ring, U_neg_x]
  · exact U_neg_x s u (v - p)
  · exact U_neg_x s u (v + p)
  · rfl

lemma uwDouble_neg_y (p s : ℕ) (u v : ℤ) : uwDouble p s u (-v) = uwDouble p s u v := by
  unfold uwDouble
  simp only [Int.natAbs_neg, neg_neg]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_neg_y p u v
  · exact U_neg_y s (u - p) v
  · exact U_neg_y s (u + p) v
  · rw [show -v - (p : ℤ) = -(v + p) by ring, U_neg_y]
  · rw [show -v + (p : ℤ) = -(v - p) by ring, U_neg_y]
  · rfl

lemma uwDouble_swap (p s : ℕ) (u v : ℤ) : uwDouble p s v u = uwDouble p s u v := by
  unfold uwDouble
  have hcomm : v.natAbs + u.natAbs = u.natAbs + v.natAbs := Nat.add_comm _ _
  rw [hcomm]
  split_ifs
  all_goals try (exfalso; omega)
  · exact U_swap p u v
  · exact U_swap s u (v - p)
  · exact U_swap s u (v + p)
  · exact U_swap s (u - p) v
  · exact U_swap s (u + p) v
  · rfl

lemma uw_double_east_nbr {p s : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) (hs : s < p)
    {u v u' v' : ℤ}
    (hu : (v.natAbs : ℤ) < u) (hout : p < u.natAbs + v.natAbs)
    (hadj : (u' - u).natAbs + (v' - v).natAbs = 1) :
    uwDouble p s u' v' = U s (u' - p) v' := by
  have hge1 : (v'.natAbs : ℤ) ≤ u' := by omega
  have hge2 : p ≤ u'.natAbs + v'.natAbs := by omega
  by_cases hbound : u'.natAbs + v'.natAbs = p
  · have hle : u'.natAbs + v'.natAbs ≤ p := le_of_eq hbound
    simp only [uwDouble, hle, ↓reduceIte]
    by_cases htip : u' = p ∧ v' = 0
    · rcases htip with ⟨rfl, rfl⟩
      have h1 : U p (p : ℤ) 0 = true := by
        rw [hinv.1 (p : ℤ) 0 (by omega)]; left; exact ⟨rfl, rfl⟩
      rw [h1, sub_self, U_zero_zero]
    · have hfalse : U p u' v' = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        rw [hinv.1 u' v' hbound] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact htip ⟨h1, h2⟩
        · omega
        · omega
        · omega
      have hdiag : U s (u' - p) v' = false := by
        apply U_abs_eq_false s
        · omega
        · omega
      rw [hfalse, hdiag]
  · have hgt : p < u'.natAbs + v'.natAbs := by omega
    by_cases hstr : (v'.natAbs : ℤ) < u'
    · simp only [uwDouble, show ¬(u'.natAbs + v'.natAbs ≤ p) by omega, hstr, ↓reduceIte]
    · have heq : u' = (v'.natAbs : ℤ) := by omega
      have hfalse1 : uwDouble p s u' v' = false := by
        unfold uwDouble
        split_ifs <;> try (exfalso; omega)
        rfl
      have hfalse2 : U s (u' - p) v' = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        have hsup := U_support s (u' - p) v' h
        omega
      rw [hfalse1, hfalse2]

lemma uw_doubling {p : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) :
    ∀ s ≤ p, ∀ u v : ℤ, U (p + s) u v = uwDouble p s u v := by
  intro s hs
  induction s with
  | zero =>
    intro u v
    simp only [Nat.add_zero]
    unfold uwDouble
    split_ifs with h0 h1 h2 h3 h4
    · rfl
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 (u - p) v = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 (u + p) v = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 u (v - p) = false := by simp [U]; omega
      rw [hL, hR]
    · have hL : U p u v = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        have := U_support p u v h; omega
      have hR : U 0 u (v + p) = false := by simp [U]; omega
      rw [hL, hR]
    · by_contra h; simp only [Bool.not_eq_false] at h
      have := U_support p u v h; omega
  | succ s ih =>
    have hs_lt : s < p := by omega
    have hih := ih (by omega)
    have hcore : ∀ u v : ℤ,
        (u.natAbs + v.natAbs ≤ p ∨ (v.natAbs : ℤ) < u ∨ u.natAbs = v.natAbs) →
        U (p + (s + 1)) u v = uwDouble p (s + 1) u v := by
      intro u v hcase
      rcases hcase with hin | heast | hdiag
      · -- Region 1: inside D(p)
        simp only [uwDouble, hin, ↓reduceIte]
        rw [show p + (s + 1) = (p + s) + 1 by omega]
        cases hup : U p u v
        · have hus : U (p + s) u v = false := by
            rw [hih]; simp [uwDouble, hin, hup]
          have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
            have h1 := hinv.2 u v hin hup
            have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
            omega
          simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
        · exact U_mono_le (by omega) hup
      · -- Region 3: strict East wedge (if outside D(p))
        by_cases hin : u.natAbs + v.natAbs ≤ p
        · simp only [uwDouble, hin, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          cases hup : U p u v
          · have hus : U (p + s) u v = false := by
              rw [hih]; simp [uwDouble, hin, hup]
            have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
              have h1 := hinv.2 u v hin hup
              have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
              omega
            simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
          · exact U_mono_le (by omega) hup
        · have hout : p < u.natAbs + v.natAbs := by omega
          simp only [uwDouble, hin, heast, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          simp only [U]
          have hself : U (p + s) u v = U s (u - p) v := by
            rw [hih]; simp only [uwDouble, hin, heast, ↓reduceIte]
          have hn1 : U (p + s) (u + 1) v = U s (u - p + 1) v := by
            rw [hih, show u - p + 1 = (u + 1) - p by ring]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn2 : U (p + s) (u - 1) v = U s (u - p - 1) v := by
            rw [hih, show u - p - 1 = (u - 1) - p by ring]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn3 : U (p + s) u (v + 1) = U s (u - p) (v + 1) := by
            rw [hih]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          have hn4 : U (p + s) u (v - 1) = U s (u - p) (v - 1) := by
            rw [hih]
            exact uw_double_east_nbr hp hinv hs_lt heast hout (by omega)
          rw [hself]
          congr 1
          have hnbr : uwNbrs (U (p + s)) u v = uwNbrs (U s) (u - p) v := by
            unfold uwNbrs; rw [hn1, hn2, hn3, hn4]
          rw [hnbr]
      · -- Region 2: diagonal u.natAbs = v.natAbs
        by_cases hin : u.natAbs + v.natAbs ≤ p
        · simp only [uwDouble, hin, ↓reduceIte]
          rw [show p + (s + 1) = (p + s) + 1 by omega]
          cases hup : U p u v
          · have hus : U (p + s) u v = false := by
              rw [hih]; simp [uwDouble, hin, hup]
            have hnbr : 2 ≤ uwNbrs (U (p + s)) u v := by
              have h1 := hinv.2 u v hin hup
              have h2 := uwNbrs_mono (U p) (U (p + s)) (fun a b hab => U_mono_le (Nat.le_add_right p s) hab) u v
              omega
            simp [U, hus, show uwNbrs (U (p + s)) u v ≠ 1 by omega]
          · exact U_mono_le (by omega) hup
        · have hu0 : u ≠ 0 := by omega
          have hL : U (p + (s + 1)) u v = false := U_abs_eq_false _ hu0 hdiag
          have hR : uwDouble p (s + 1) u v = false := by
            unfold uwDouble
            split_ifs <;> try (exfalso; omega)
            rfl
          rw [hL, hR]
    intro u v
    by_cases h1 : (v.natAbs : ℤ) < u
    · exact hcore u v (Or.inr (Or.inl h1))
    · by_cases h2 : (v.natAbs : ℤ) < -u
      · rw [← U_neg_x, ← uwDouble_neg_x]
        exact hcore (-u) v (Or.inr (Or.inl h2))
      · by_cases h3 : (u.natAbs : ℤ) < v
        · rw [← U_swap, ← uwDouble_swap]
          exact hcore v u (Or.inr (Or.inl h3))
        · by_cases h4 : (u.natAbs : ℤ) < -v
          · rw [← U_neg_y, ← uwDouble_neg_y, ← U_swap, ← uwDouble_swap]
            exact hcore (-v) u (Or.inr (Or.inl h4))
          · exact hcore u v (Or.inr (Or.inr (by omega)))

lemma uw_inv_double {p : ℕ} (hp : 1 ≤ p) (hpar : p = 1 ∨ 2 ∣ p) (hinv : UWInv p) :
    UWInv (2 * p) := by
  have h2p : ∀ u v : ℤ, U (2 * p) u v = uwDouble p p u v := by
    intro u v
    rw [show 2 * p = p + p by omega]
    exact uw_doubling hp hinv p (le_refl p) u v
  constructor
  · -- Part 1: Tips at |u| + |v| = 2p
    intro u v hsum
    have hout : ¬(u.natAbs + v.natAbs ≤ p) := by omega
    rw [h2p u v]
    have heast_tip : ∀ a b : ℤ, a.natAbs + b.natAbs = 2 * p → (b.natAbs : ℤ) < a →
        (U p (a - p) b = true ↔ a = (2 * p : ℕ) ∧ b = 0) := by
      intro a b hab hlt
      by_cases ha : (p : ℤ) ≤ a
      · have hs : (a - p).natAbs + b.natAbs = p := by omega
        rw [hinv.1 (a - p) b hs]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
        · rintro ⟨h1, h2⟩; left; omega
      · constructor
        · intro h
          have := U_support p (a - p) b h
          omega
        · intro h; omega
    unfold uwDouble
    simp only [hout, ↓reduceIte]
    split_ifs with h1 h2 h3 h4
    · rw [heast_tip u v hsum h1]; omega
    · have := heast_tip (-u) v (by omega) h2
      rw [show (-u) - p = -(u + p) by ring, U_neg_x] at this
      rw [this]; omega
    · have := heast_tip v u (by omega) h3
      rw [U_swap] at this
      rw [this]; omega
    · have := heast_tip (-v) u (by omega) h4
      rw [show (-v) - p = -(v + p) by ring, U_neg_x, U_swap] at this
      rw [this]; omega
    · simp only [false_iff]
      omega
  · -- Part 2: Frozen diamond |u| + |v| <= 2p
    intro u v hle hfalse
    by_cases hin : u.natAbs + v.natAbs ≤ p
    · have hup : U p u v = false := by
        rw [h2p] at hfalse; simp [uwDouble, hin] at hfalse; exact hfalse
      have h1 := hinv.2 u v hin hup
      have h2 := uwNbrs_mono (U p) (U (2 * p)) (fun a b hab => U_mono_le (by omega : p ≤ 2 * p) hab) u v
      omega
    · -- Outside D(p): reduce by D4 symmetry to either (0 < u = v) or (|v| < u)
      have hcore_diag : ∀ w : ℤ, 0 < w → p < 2 * w.natAbs → 2 * w.natAbs ≤ 2 * p →
          2 ≤ uwNbrs (U (2 * p)) w w := by
        intro w hw hgt hle2
        by_cases hwp : w = p
        · subst hwp
          have hnbr1 : U (2 * p) (p : ℤ) ((p : ℤ) - 1) = true := by
            rw [h2p]
            by_cases hp1 : p = 1
            · subst hp1
              simp only [uwDouble]
              have hle1 : ((1 : ℕ) : ℤ).natAbs + (((1 : ℕ) : ℤ) - 1).natAbs ≤ 1 := by decide
              simp only [hle1, ↓reduceIte]
              rw [U_one_iff]; decide
            · have hout1 : ¬(((p : ℤ)).natAbs + (((p : ℤ) - 1)).natAbs ≤ p) := by omega
              have hlt1 : ((((p : ℤ) - 1)).natAbs : ℤ) < (p : ℤ) := by omega
              simp only [uwDouble, hout1, hlt1, ↓reduceIte, sub_self]
              exact uw_tip_pred hp hinv
          have hnbr2 : U (2 * p) ((p : ℤ) - 1) (p : ℤ) = true := by
            rw [U_swap]; exact hnbr1
          unfold uwNbrs
          rw [hnbr1, hnbr2]
          simp only [Bool.toNat_true]
          omega
        · -- w < p, so p >= 2 and 2 | p, hence 2w >= p + 2
          have hp2 : 2 ≤ p := by omega
          have heven : 2 ∣ p := by
            rcases hpar with rfl | he
            · omega
            · exact he
          have hw2 : p + 2 ≤ 2 * w.natAbs := by
            rcases heven with ⟨q, hq⟩; omega
          -- Consider Q = (w - p, w) on boundary of D(p)
          have hQsum : (w - p).natAbs + w.natAbs = p := by omega
          have hQfalse : U p (w - p) w = false := by
            by_contra h
            simp only [Bool.not_eq_false] at h
            rw [hinv.1 (w - p) w hQsum] at h
            omega
          have hQnbrs : 2 ≤ uwNbrs (U p) (w - p) w := hinv.2 (w - p) w (le_of_eq hQsum) hQfalse
          have hQout1 : U p (w - p - 1) w = false := by
            by_contra h; simp only [Bool.not_eq_false] at h
            have := U_support p (w - p - 1) w h; omega
          have hQout2 : U p (w - p) (w + 1) = false := by
            by_contra h; simp only [Bool.not_eq_false] at h
            have := U_support p (w - p) (w + 1) h; omega
          unfold uwNbrs at hQnbrs
          rw [hQout1, hQout2] at hQnbrs
          have hP1 : U p (w - p) (w - 1) = true := by
            cases hv1 : U p (w - p) (w - 1)
            · cases hv2 : U p (w - p + 1) w <;> simp [hv1, hv2] at hQnbrs
            · rfl
          have hP2 : U p (w - p + 1) w = true := by
            cases hv2 : U p (w - p + 1) w
            · cases hv1 : U p (w - p) (w - 1) <;> simp [hv1, hv2] at hQnbrs
            · rfl
          have hnbr1 : U (2 * p) w (w - 1) = true := by
            rw [h2p]
            have ho : ¬(w.natAbs + (w - 1).natAbs ≤ p) := by omega
            have hl : ((w - 1).natAbs : ℤ) < w := by omega
            simp only [uwDouble, ho, hl, ↓reduceIte]
            exact hP1
          have hnbr2 : U (2 * p) (w - 1) w = true := by
            rw [U_swap]; exact hnbr1
          unfold uwNbrs
          rw [hnbr1, hnbr2]
          simp only [Bool.toNat_true]
          omega
      have hcore_east : ∀ a b : ℤ, p < a.natAbs + b.natAbs → a.natAbs + b.natAbs ≤ 2 * p →
          (b.natAbs : ℤ) < a → U (2 * p) a b = false → 2 ≤ uwNbrs (U (2 * p)) a b := by
        intro a b hout hle2 hlt hfa
        have hxfalse : U p (a - p) b = false := by
          rw [h2p] at hfa
          simp only [uwDouble, show ¬(a.natAbs + b.natAbs ≤ p) by omega, hlt, ↓reduceIte] at hfa
          exact hfa
        have hxle : (a - p).natAbs + b.natAbs ≤ p := by omega
        have hxnbrs : 2 ≤ uwNbrs (U p) (a - p) b := hinv.2 (a - p) b hxle hxfalse
        have htrans : ∀ a' b' : ℤ, (a' - a).natAbs + (b' - b).natAbs = 1 →
            U p (a' - p) b' = true → U (2 * p) a' b' = true := by
          intro a' b' hadj htrue
          have hsup := U_support p (a' - p) b' htrue
          have hge1 : (b'.natAbs : ℤ) ≤ a' := by omega
          have hge2 : p ≤ a'.natAbs + b'.natAbs := by omega
          rw [h2p]
          by_cases hbnd : a'.natAbs + b'.natAbs ≤ p
          · simp only [uwDouble, hbnd, ↓reduceIte]
            have hsum_eq : a'.natAbs + b'.natAbs = p := by omega
            -- Then (a' - p) + |b'| = 0, so |a' - p| = |b'|, hence a' = p ∧ b' = 0
            have hzero : a' = p ∧ b' = 0 := by
              by_contra hne
              have ha0 : a' - p ≠ 0 := by omega
              have hdiag := U_abs_eq_false p ha0 (by omega : (a' - p).natAbs = b'.natAbs)
              rw [hdiag] at htrue; exact Bool.false_ne_true htrue
            rcases hzero with ⟨rfl, rfl⟩
            rw [hinv.1 (p : ℤ) 0 (by omega)]; left; exact ⟨rfl, rfl⟩
          · by_cases hstr : (b'.natAbs : ℤ) < a'
            · simp only [uwDouble, hbnd, hstr, ↓reduceIte]; exact htrue
            · -- Hit diagonal a' = |b'|, so |a' - p| + |b'| >= p, hence = p and must be tip (0, ±p)
              exfalso
              have hsum_x : (a' - p).natAbs + b'.natAbs = p := by omega
              rw [hinv.1 (a' - p) b' hsum_x] at htrue
              rcases htrue with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · omega
              · omega
              · -- (a' - p, b') = (0, p), so (a', b') = (p, p); only adjacent cell in east wedge inside D(2p) is (p, p - 1)
                have hab : a = p ∧ b = (p : ℤ) - 1 := by omega
                rcases hab with ⟨rfl, rfl⟩
                have htp := uw_tip_pred hp hinv
                rw [sub_self, htp] at hxfalse
                exact Bool.noConfusion hxfalse
              · -- (a' - p, b') = (0, -p), so (a', b') = (p, -p); only adjacent cell is (p, -(p - 1))
                have hab : a = p ∧ b = -((p : ℤ) - 1) := by omega
                rcases hab with ⟨rfl, rfl⟩
                have htp : U p 0 (-((p : ℤ) - 1)) = true := by
                  rw [U_neg_y]; exact uw_tip_pred hp hinv
                rw [sub_self, htp] at hxfalse
                exact Bool.noConfusion hxfalse
        have hstep : ∀ a' b' : ℤ, (a' - a).natAbs + (b' - b).natAbs = 1 →
            (U p (a' - p) b').toNat ≤ (U (2 * p) a' b').toNat := fun a' b' hadj => by
          cases hv : U p (a' - p) b'
          · simp
          · simp [htrans a' b' hadj hv]
        unfold uwNbrs at hxnbrs ⊢
        have h1 := hstep (a + 1) b (by omega)
        have h2 := hstep (a - 1) b (by omega)
        have h3 := hstep a (b + 1) (by omega)
        have h4 := hstep a (b - 1) (by omega)
        rw [show a + 1 - p = a - p + 1 by ring] at h1
        rw [show a - 1 - p = a - p - 1 by ring] at h2
        omega
      -- Dispatch all 4 wedges and 4 diagonal rays using D4 symmetry
      have hnbr_neg_x : ∀ a b : ℤ, uwNbrs (U (2 * p)) (-a) b = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [show -a + 1 = -(a - 1) by ring, show -a - 1 = -(a + 1) by ring,
          U_neg_x, U_neg_x, U_neg_x, U_neg_x]; omega
      have hnbr_neg_y : ∀ a b : ℤ, uwNbrs (U (2 * p)) a (-b) = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [show -b + 1 = -(b - 1) by ring, show -b - 1 = -(b + 1) by ring,
          U_neg_y, U_neg_y, U_neg_y, U_neg_y]; omega
      have hnbr_swap : ∀ a b : ℤ, uwNbrs (U (2 * p)) b a = uwNbrs (U (2 * p)) a b := fun a b => by
        unfold uwNbrs
        rw [U_swap (2 * p) (b + 1) a, U_swap (2 * p) (b - 1) a,
          U_swap (2 * p) b (a + 1), U_swap (2 * p) b (a - 1)]; omega
      by_cases h1 : (v.natAbs : ℤ) < u
      · exact hcore_east u v (by omega) hle h1 hfalse
      · by_cases h2 : (v.natAbs : ℤ) < -u
        · rw [← hnbr_neg_x]
          exact hcore_east (-u) v (by omega) (by omega) h2 (by rw [U_neg_x]; exact hfalse)
        · by_cases h3 : (u.natAbs : ℤ) < v
          · rw [← hnbr_swap]
            exact hcore_east v u (by omega) (by omega) h3 (by rw [U_swap]; exact hfalse)
          · by_cases h4 : (u.natAbs : ℤ) < -v
            · rw [← hnbr_neg_y, ← hnbr_swap]
              exact hcore_east (-v) u (by omega) (by omega) h4 (by rw [U_swap, U_neg_y]; exact hfalse)
            · -- Diagonal: u.natAbs = v.natAbs > 0
              have heq : u.natAbs = v.natAbs := by omega
              have hu_pos : 0 < (u.natAbs : ℤ) := by omega
              have hnat : uwNbrs (U (2 * p)) (u.natAbs : ℤ) (v.natAbs : ℤ) = uwNbrs (U (2 * p)) u v := by
                have hx : ∀ a b : ℤ, uwNbrs (U (2 * p)) (a.natAbs : ℤ) b = uwNbrs (U (2 * p)) a b := fun a b => by
                  rcases Int.natAbs_eq a with h | h
                  · rw [← h]
                  · conv_rhs => rw [h]; rw [hnbr_neg_x]
                have hy : ∀ a b : ℤ, uwNbrs (U (2 * p)) a (b.natAbs : ℤ) = uwNbrs (U (2 * p)) a b := fun a b => by
                  rcases Int.natAbs_eq b with h | h
                  · rw [← h]
                  · conv_rhs => rw [h]; rw [hnbr_neg_y]
                rw [hy, hx]
              rw [← hnat, ← heq]
              exact hcore_diag (u.natAbs : ℤ) hu_pos (by omega) (by omega)

theorem uw_inv_pow2 : ∀ m : ℕ, UWInv (2 ^ m)
  | 0 => by
    constructor
    · intro u v hsum
      rw [show (2 : ℕ) ^ 0 = 1 by norm_num] at hsum ⊢
      rw [U_one_iff]
      simp only [hsum, le_refl, decide_true, true_iff]
      omega
    · intro u v hle hfalse
      rw [show (2 : ℕ) ^ 0 = 1 by norm_num] at hle hfalse ⊢
      rw [U_one_iff] at hfalse
      simp only [decide_eq_false_iff_not] at hfalse
      omega
  | m + 1 => by
    rw [pow_succ']
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpar : 2 ^ m = 1 ∨ 2 ∣ 2 ^ m := by
      cases m with
      | zero => left; rfl
      | succ k => right; rw [pow_succ']; exact dvd_mul_right 2 _
    exact uw_inv_double hp hpar (uw_inv_pow2 m)

/-! ### Section 3: Exact cardinality of U(2^m) -/

noncomputable def box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)

noncomputable def uwSet (t : ℕ) : Finset (ℤ × ℤ) :=
  (box t).filter (fun q => U t q.1 q.2)

lemma mem_box_iff (R : ℕ) (q : ℤ × ℤ) :
    q ∈ box R ↔ -(R : ℤ) ≤ q.1 ∧ q.1 ≤ R ∧ -(R : ℤ) ≤ q.2 ∧ q.2 ≤ R := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma mem_uwSet_iff (t : ℕ) (q : ℤ × ℤ) : q ∈ uwSet t ↔ U t q.1 q.2 = true := by
  simp only [uwSet, Finset.mem_filter, mem_box_iff, and_iff_right_iff_imp]
  intro h
  have := U_support t q.1 q.2 h
  omega

lemma uwSet_card_one : (uwSet 1).card = 5 := by
  have heq : uwSet 1 = ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [mem_uwSet_iff, U_one_iff, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [heq]
  decide

lemma uwSet_card_slice {p s : ℕ} (hp : 1 ≤ p) (hinv : UWInv p) (hs : s ≤ p) :
    (uwSet (p + s)).card + (if s = p then 11 else 3) = (uwSet p).card + 3 * (uwSet s).card := by
  have h2p : ∀ u v : ℤ, U (p + s) u v = uwDouble p s u v := uw_doubling hp hinv s hs
  -- Partition uwSet s into {(0, 0)} and 4 open diagonal wedges
  let WE := (uwSet s).filter (fun q => (q.2.natAbs : ℤ) < q.1)
  let WW := (uwSet s).filter (fun q => (q.2.natAbs : ℤ) < -q.1)
  let WN := (uwSet s).filter (fun q => (q.1.natAbs : ℤ) < q.2)
  let WS := (uwSet s).filter (fun q => (q.1.natAbs : ℤ) < -q.2)
  have hWW : WW.card = WE.card := by
    refine Finset.card_bij (fun q _ => (-q.1, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [WW, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [WW, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp only [neg_neg]; exact hq.2⟩
  have hWN : WN.card = WE.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [WN, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [WN, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, hq.2⟩
  have hWS : WS.card = WE.card := by
    refine Finset.card_bij (fun q _ => (-q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [WS, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x, U_swap]; exact hq.1, hq.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(q.2, -q.1), ?_, by simp⟩
      simp only [WS, WE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_y, U_swap]; exact hq.1, by simp only [neg_neg]; exact hq.2⟩
  have hpart_s : uwSet s = {(0, 0)} ∪ (WE ∪ WW ∪ WN ∪ WS) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, WE, WW, WN, WS, mem_uwSet_iff]
    constructor
    · intro hq
      by_cases h0 : q = (0, 0)
      · left; exact h0
      · right
        have hne : q.1.natAbs ≠ q.2.natAbs := by
          intro heq
          have hx0 : q.1 ≠ 0 := by intro h; apply h0; ext <;> omega
          have := U_abs_eq_false s hx0 heq
          rw [this] at hq; exact Bool.false_ne_true hq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hq, by omega⟩
          · right; exact ⟨hq, by omega⟩
        · by_cases hx : 0 < q.1
          · left; left; left; exact ⟨hq, by omega⟩
          · left; left; right; exact ⟨hq, by omega⟩
    · rintro (rfl | ((((h | h) | h) | h)))
      · exact U_zero_zero s
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
  have hcard_s : (uwSet s).card = 4 * WE.card + 1 := by
    rw [hpart_s]
    have hd1 : Disjoint ({(0, 0)} : Finset (ℤ × ℤ)) (WE ∪ WW ∪ WN ∪ WS) := by
      simp [WE, WW, WN, WS]
    have hd2 : Disjoint (WE ∪ WW ∪ WN) WS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WW, WN, WS]
      rintro q (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)) ⟨_, h'⟩ <;> omega
    have hd3 : Disjoint (WE ∪ WW) WN := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WW, WN]
      rintro q (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> omega
    have hd4 : Disjoint WE WW := by
      simp only [Finset.disjoint_left, Finset.mem_filter, WE, WW]
      rintro q ⟨_, h⟩ ⟨_, h'⟩; omega
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
      Finset.card_singleton, hWW, hWN, hWS]
    omega
  -- Partition uwSet (p + s) into uwSet p and 4 outer wedges OE, OW, ON, OS
  let OE := (uwSet (p + s)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.2.natAbs : ℤ) < q.1)
  let OW := (uwSet (p + s)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.2.natAbs : ℤ) < -q.1)
  let ON := (uwSet (p + s)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.1.natAbs : ℤ) < q.2)
  let OS := (uwSet (p + s)).filter (fun q => p < q.1.natAbs + q.2.natAbs ∧ (q.1.natAbs : ℤ) < -q.2)
  have hOW : OW.card = OE.card := by
    refine Finset.card_bij (fun q _ => (-q.1, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [OW, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp [hq.2.1], hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [OW, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x]; exact hq.1, by simp [hq.2.1], by simp only [neg_neg]; exact hq.2.2⟩
  have hON : ON.card = OE.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [ON, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, by omega, hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> [exact h.2; exact h.1]
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [ON, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_swap]; exact hq.1, by omega, hq.2.2⟩
  have hOS : OS.card = OE.card := by
    refine Finset.card_bij (fun q _ => (-q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [OS, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_x, U_swap]; exact hq.1, by omega, hq.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      refine ⟨(q.2, -q.1), ?_, by simp⟩
      simp only [OS, OE, Finset.mem_filter, mem_uwSet_iff] at hq ⊢
      exact ⟨by rw [U_neg_y, U_swap]; exact hq.1, by omega, by simp only [neg_neg]; exact hq.2.2⟩
  have hpart_2p : uwSet (p + s) = uwSet p ∪ (OE ∪ OW ∪ ON ∪ OS) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS, mem_uwSet_iff]
    constructor
    · intro hq
      by_cases hin : q.1.natAbs + q.2.natAbs ≤ p
      · left; rw [h2p] at hq; simp [uwDouble, hin] at hq; exact hq
      · right
        have hout : p < q.1.natAbs + q.2.natAbs := by omega
        have hne : q.1.natAbs ≠ q.2.natAbs := by
          intro heq
          have hx0 : q.1 ≠ 0 := by omega
          have := U_abs_eq_false (p + s) hx0 heq
          rw [this] at hq; exact Bool.false_ne_true hq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hq, hout, by omega⟩
          · right; exact ⟨hq, hout, by omega⟩
        · by_cases hx : 0 < q.1
          · left; left; left; exact ⟨hq, hout, by omega⟩
          · left; left; right; exact ⟨hq, hout, by omega⟩
    · rintro (h | ((((h | h) | h) | h)))
      · exact U_mono_le (by omega) h
      · exact h.1
      · exact h.1
      · exact h.1
      · exact h.1
  have hcard_2p : (uwSet (p + s)).card = (uwSet p).card + 4 * OE.card := by
    rw [hpart_2p]
    have hd1 : Disjoint (uwSet p) (OE ∪ OW ∪ ON ∪ OS) := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS, mem_uwSet_iff]
      intro q hq h
      have hsup := U_support p q.1 q.2 hq
      rcases h with (((⟨_, h, _⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩) | ⟨_, h, _⟩) <;> omega
    have hd2 : Disjoint (OE ∪ OW ∪ ON) OS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON, OS]
      rintro q (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)) ⟨_, _, h'⟩ <;> omega
    have hd3 : Disjoint (OE ∪ OW) ON := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, OE, OW, ON]
      rintro q (⟨_, _, h⟩ | ⟨_, _, h⟩) ⟨_, _, h'⟩ <;> omega
    have hd4 : Disjoint OE OW := by
      simp only [Finset.disjoint_left, Finset.mem_filter, OE, OW]
      rintro q ⟨_, _, h⟩ ⟨_, _, h'⟩; omega
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd4,
      hOW, hON, hOS]
    omega
  -- Bijection between (WE ∪ WN ∪ WS) \ {(0, p), (0, -p)} and OE via (x, y) ↦ (x + p, y)
  let S3 := (WE ∪ WN ∪ WS) \ {(0, (p : ℤ)), (0, -(p : ℤ))}
  have hOE : OE.card = S3.card := by
    symm
    refine Finset.card_bij (fun q _ => (q.1 + p, q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [S3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, WE, WN, WS, mem_uwSet_iff] at hq
      rcases hq with ⟨h3, hnt⟩
      have hU : U s q.1 q.2 = true := by
        rcases h3 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hsup := U_support s q.1 q.2 hU
      have hpos : 0 < q.1 + (q.2.natAbs : ℤ) := by
        rcases h3 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
      have hout : p < (q.1 + p).natAbs + q.2.natAbs := by omega
      have hlt : (q.2.natAbs : ℤ) < q.1 + p := by
        by_contra hle
        have heq : q.1.natAbs + q.2.natAbs = p := by omega
        have hsp : s = p := by omega
        subst s
        rw [hinv.1 q.1 q.2 heq] at hU
        rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · apply hnt; left; ext <;> assumption
        · apply hnt; right; ext <;> assumption
      simp only [OE, Finset.mem_filter, mem_uwSet_iff]
      refine ⟨?_, hout, hlt⟩
      rw [h2p]; simp only [uwDouble, show ¬((q.1 + p).natAbs + q.2.natAbs ≤ p) by omega, hlt,
        ↓reduceIte, add_sub_cancel_right]
      exact hU
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
    · intro q hq
      simp only [OE, Finset.mem_filter, mem_uwSet_iff] at hq
      rcases hq with ⟨hU2, hout, hlt⟩
      rw [h2p] at hU2
      simp only [uwDouble, show ¬(q.1.natAbs + q.2.natAbs ≤ p) by omega, hlt, ↓reduceIte] at hU2
      refine ⟨(q.1 - p, q.2), ?_, by ext <;> [ring; rfl]⟩
      have hne : (q.1 - p).natAbs ≠ q.2.natAbs := by
        intro heq
        have hx0 : q.1 - p ≠ 0 := by omega
        have := U_abs_eq_false s hx0 heq
        rw [this] at hU2; exact Bool.false_ne_true hU2
      simp only [S3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, WE, WN, WS, mem_uwSet_iff]
      refine ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with h1 | h2
        · by_cases hy : 0 < q.2
          · left; right; exact ⟨hU2, by omega⟩
          · right; exact ⟨hU2, by omega⟩
        · left; left; exact ⟨hU2, by omega⟩
      · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> omega
  have hu3 : (WE ∪ WN ∪ WS).card = 3 * WE.card := by
    have hd_wn : Disjoint (WE ∪ WN) WS := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter, WE, WN, WS]
      rintro q (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> omega
    have hd_we : Disjoint WE WN := by
      simp only [Finset.disjoint_left, Finset.mem_filter, WE, WN]
      rintro q ⟨_, h⟩ ⟨_, h'⟩; omega
    rw [Finset.card_union_of_disjoint hd_wn, Finset.card_union_of_disjoint hd_we, hWN, hWS]
    omega
  by_cases hsp : s = p
  · subst s
    rw [if_pos rfl]
    have hsub : ({(0, (p : ℤ)), (0, -(p : ℤ))} : Finset (ℤ × ℤ)) ⊆ WE ∪ WN ∪ WS := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_union, Finset.mem_filter, WE, WN, WS, mem_uwSet_iff]
      rcases hq with rfl | rfl
      · left; right
        exact ⟨by rw [hinv.1 0 (p : ℤ) (by omega)]; right; right; left; exact ⟨rfl, rfl⟩, by omega⟩
      · right
        exact ⟨by rw [hinv.1 0 (-(p : ℤ)) (by omega)]; right; right; right; exact ⟨rfl, rfl⟩, by omega⟩
    have hpair : ({(0, (p : ℤ)), (0, -(p : ℤ))} : Finset (ℤ × ℤ)).card = 2 := by
      rw [Finset.card_pair]
      intro h; simp only [Prod.mk.injEq] at h; omega
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    change S3.card + _ = _ at hc
    rw [hpair, hu3] at hc
    omega
  · rw [if_neg hsp]
    have hS3 : S3 = WE ∪ WN ∪ WS := by
      ext q
      simp only [S3, Finset.mem_sdiff, and_iff_left_iff_imp]
      intro hq hbad
      simp only [Finset.mem_union, Finset.mem_filter, mem_uwSet_iff, WE, WN, WS] at hq
      have hq' : U s q.1 q.2 = true := by rcases hq with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hsup := U_support s q.1 q.2 hq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
      rcases hbad with rfl | rfl <;> simp at hsup <;> omega
    rw [hS3, hu3] at hOE
    omega

theorem uwSet_card_pow2 : ∀ m : ℕ, 3 * (uwSet (2 ^ m)).card = 4 ^ (m + 1) + 11
  | 0 => by rw [pow_zero, uwSet_card_one]; norm_num
  | m + 1 => by
    rw [pow_succ']
    have h := uwSet_card_slice (Nat.one_le_two_pow (n := m)) (uw_inv_pow2 m) (le_refl _)
    rw [if_pos (show (2 : ℕ) ^ m = 2 ^ m by rfl)] at h
    rw [show 2 * 2 ^ m = 2 ^ m + 2 ^ m by omega]
    have ih := uwSet_card_pow2 m
    rw [show 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) by ring]
    omega



private theorem uwSet_card_zero : (uwSet 0).card = 1 := by
  have h : uwSet 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp [mem_uwSet_iff, U]
  rw [h, Finset.card_singleton]

theorem uwSet_card_before_pow2 : ∀ m : ℕ, 3 * (uwSet (2 ^ m - 1)).card + 1 = 4 ^ (m + 1)
  | 0 => by norm_num [uwSet_card_zero]
  | m + 1 => by
    have hp : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_two_pow
    have he : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [pow_succ]; omega
    rw [he]
    have h := uwSet_card_slice hp (uw_inv_pow2 m) (show 2 ^ m - 1 ≤ 2 ^ m by omega)
    rw [if_neg (show 2 ^ m - 1 ≠ 2 ^ m by omega)] at h
    have h' := uwSet_card_pow2 m
    have ih := uwSet_card_before_pow2 m
    rw [pow_succ (4 : ℕ) (m + 1)]
    omega

private theorem card_nbrs_eq (t : ℕ) (x y : ℤ)
    (ih : ∀ x y : ℤ, (x, y) ∈ gen t ↔ U t x y = true) :
    ((nbrs (x, y)).filter (fun p => p ∈ gen t)).card = uwNbrs (U t) x y := by
  have h (x' y' : ℤ) : (x', y') ∈ gen t ↔ U t x' y' = true := ih x' y'
  simp only [nbrs, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, uwNbrs]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [h]
  have h01 : (x + 1, y) ≠ (x - 1, y) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h02 : (x + 1, y) ≠ (x, y + 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h03 : (x + 1, y) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h12 : (x - 1, y) ≠ (x, y + 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h13 : (x - 1, y) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h23 : (x, y + 1) ≠ (x, y - 1) := by simp only [ne_eq, Prod.mk.injEq]; omega
  cases he : U t (x + 1) y <;> cases hw : U t (x - 1) y <;>
    cases hn : U t x (y + 1) <;> cases hs : U t x (y - 1) <;>
    simp (disch := simp [Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12, h13, h23])
      [he, hw, hn, hs, Finset.card_insert_of_notMem]

private theorem nbrs_symm {p q : ℤ × ℤ} (h : q ∈ nbrs p) : p ∈ nbrs q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [nbrs, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  rcases h with h | h | h | h
  · right; left; omega
  · left; omega
  · right; right; right; omega
  · right; right; left; omega

theorem gen_mem_iff : ∀ t : ℕ, ∀ x y : ℤ, (x, y) ∈ gen t ↔ U t x y = true := by
  intro t
  induction t with
  | zero => intro x y; simp [gen, U]
  | succ t ih =>
    intro x y
    have hcard := card_nbrs_eq t x y ih
    simp only [gen, U, Finset.mem_union, Finset.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
    rw [hcard, ← ih]
    constructor
    · rintro (h | ⟨_, _, hn⟩)
      · exact Or.inl h
      · exact Or.inr hn
    · rintro (h | hn)
      · exact Or.inl h
      · by_cases h : (x, y) ∈ gen t
        · exact Or.inl h
        · right
          refine ⟨?_, h, hn⟩
          have hpos : 0 < ((nbrs (x, y)).filter (fun p => p ∈ gen t)).card := by omega
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hp).2, nbrs_symm (Finset.mem_filter.mp hp).1⟩

private theorem gen_eq (t : ℕ) : gen t = uwSet t := by
  ext ⟨x, y⟩
  rw [gen_mem_iff, mem_uwSet_iff]

def ones (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 4 ^ i

theorem ones_mul (k : ℕ) : 3 * ones k + 1 = 4 ^ k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [ones, Finset.sum_range_succ, ← ones, pow_succ]; omega

theorem uw_pow2 (h : ℕ) : uw (2 ^ h) = ones (h + 1) := by
  obtain hh := uwSet_card_before_pow2 h
  rw [uw, gen_eq]
  have := ones_mul (h + 1)
  omega

theorem uw_two (h j : ℕ) (hj : j < h) :
    uw (2 ^ h + 2 ^ j) = ones (h + 1) + 4 ^ (j + 1) := by
  have hp : 1 ≤ (2 : ℕ) ^ h := Nat.one_le_two_pow
  have hs : (2 : ℕ) ^ j - 1 < 2 ^ h := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
    omega
  have hslice := uwSet_card_slice hp (uw_inv_pow2 h) hs.le
  rw [if_neg hs.ne] at hslice
  have hfull := uwSet_card_pow2 h
  have hsmall := uwSet_card_before_pow2 j
  have hones := ones_mul (h + 1)
  rw [uw, gen_eq, show 2 ^ h + 2 ^ j - 1 = 2 ^ h + (2 ^ j - 1) by
    have : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
    omega]
  omega

end A255264

namespace A255264
open OMA.S_oeis_a255264

private theorem nth_eq_enum {P : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hr : ∀ x, P x ↔ ∃ i, f i = x) (n : ℕ) : Nat.nth P n = f n := by
  have hI : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    have hle : ∀ k, k ≤ f k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => exact (Nat.succ_le_succ ih).trans (hf (Nat.lt_succ_self k))
    exact ⟨f (n + 1), (hr _).2 ⟨_, rfl⟩, by have := hle (n + 1); omega⟩
  have hh : ∀ (i : ℕ) (h : (Set.ofPred P).Finite), i < h.toFinset.card :=
    fun _ h => (hI h).elim
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) f ?_ ?_ (hf.strictMonoOn _) (hh n)
  · intro x hx
    obtain ⟨i, hi⟩ := (hr x).1 hx
    exact ⟨i, hh i, hi⟩
  · intro i _
    exact (hr _).2 ⟨i, rfl⟩

private def weight (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private theorem weight_step (n : ℕ) (hn : 0 < n) : weight n = weight (n / 2) + n % 2 := by
  unfold weight
  rw [Nat.digits_def' (by decide : 1 < 2) hn]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [h, Nat.add_comm]

private theorem weight_even (q : ℕ) : weight (2 * q) = weight q := by
  by_cases h : q = 0
  · simp [h]
  · rw [weight_step _ (by omega), show 2 * q / 2 = q by omega, show 2 * q % 2 = 0 by omega, Nat.add_zero]

private theorem weight_odd (q : ℕ) : weight (2 * q + 1) = weight q + 1 := by
  rw [weight_step _ (by omega), show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]

private theorem weight_pow (h : ℕ) : weight (2 ^ h) = 1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ', weight_even, ih]

private theorem weight_two_pow {h j : ℕ} (hj : j < h) : weight (2 ^ h + 2 ^ j) = 2 := by
  induction j generalizing h with
  | zero =>
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [pow_succ' (2 : ℕ) h, pow_zero, weight_odd, weight_pow]
  | succ j ih =>
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [pow_succ' (2 : ℕ) h, pow_succ' (2 : ℕ) j, ← Nat.mul_add, weight_even, ih (by omega)]

private theorem one_or_two_bits (n : ℕ) :
    (weight n = 1 → ∃ h, n = 2 ^ h) ∧
    (weight n = 2 → ∃ h j, j < h ∧ n = 2 ^ h + 2 ^ j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp [weight]
    · have hq : n / 2 < n := by omega
      have hrec := ih (n / 2) hq
      have hw := weight_step n (by omega)
      by_cases he : n % 2 = 0
      · constructor
        · intro h
          obtain ⟨k, hk⟩ := hrec.1 (by omega)
          exact ⟨k + 1, by rw [pow_succ']; omega⟩
        · intro h
          obtain ⟨k, j, hj, hk⟩ := hrec.2 (by omega)
          exact ⟨k + 1, j + 1, by omega, by rw [pow_succ', pow_succ']; omega⟩
      · constructor
        · intro h
          have hz : weight (n / 2) = 0 := by omega
          have hzero : ∀ m : ℕ, weight m = 0 → m = 0 := by
            intro m
            induction m using Nat.strong_induction_on with
            | h m ih =>
              intro h
              by_contra hpos
              have hh := weight_step m (by omega)
              have := ih (m / 2) (by omega) (by omega)
              omega
          exact ⟨0, by have := hzero _ hz; simp; omega⟩
        · intro h
          obtain ⟨k, hk⟩ := hrec.1 (by omega)
          exact ⟨k + 1, 0, by omega, by rw [pow_succ', pow_zero]; omega⟩

private def tri (h : ℕ) : ℕ := h * (h + 1) / 2

private theorem tri_exact (h : ℕ) : 2 * tri h = h * (h + 1) := by
  have hh : 2 ∣ h * (h + 1) := by
    rcases Nat.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact dvd_mul_of_dvd_left (by use k; omega) _
    · exact dvd_mul_of_dvd_right (by use k + 1; omega) _
  simpa [tri, Nat.mul_comm] using Nat.div_mul_cancel hh

private theorem tri_step (h : ℕ) : tri (h + 1) = tri h + (h + 1) := by
  have ha := tri_exact h
  have hb := tri_exact (h + 1)
  nlinarith

private theorem tri_strict : StrictMono tri := strictMono_nat_of_lt_succ fun h => by rw [tri_step]; omega

private theorem tri_row (i : ℕ) : ∃ h, tri h ≤ i ∧ i < tri (h + 1) := by
  have hn : ∀ h, h ≤ tri h := by
    intro h
    induction h with
    | zero => omega
    | succ h ih => rw [tri_step]; omega
  let H : ∃ h, i < tri (h + 1) := ⟨i, by have := hn (i + 1); omega⟩
  refine ⟨Nat.find H, ?_, Nat.find_spec H⟩
  by_cases hz : Nat.find H = 0
  · rw [hz]; exact Nat.zero_le _
  · have hm := Nat.find_min H (show Nat.find H - 1 < Nat.find H by omega)
    rwa [show Nat.find H - 1 + 1 = Nat.find H by omega, not_lt] at hm

noncomputable def row (i : ℕ) : ℕ := Classical.choose (tri_row i)

private theorem row_spec (i : ℕ) : tri (row i) ≤ i ∧ i < tri (row i + 1) :=
  Classical.choose_spec (tri_row i)

private theorem row_at {h j : ℕ} (hj : j ≤ h) : row (tri h + j) = h := by
  have hs := row_spec (tri h + j)
  have hu : tri h + j < tri (h + 1) := by rw [tri_step]; omega
  rcases lt_trichotomy (row (tri h + j)) h with hl | he | hl
  · have hle := tri_strict.monotone (show _ + 1 ≤ _ from Nat.succ_le_of_lt hl)
    change tri (_ + 1) ≤ tri _ at hle
    omega
  · exact he
  · have hle := tri_strict.monotone (show _ + 1 ≤ _ from Nat.succ_le_of_lt hl)
    change tri (_ + 1) ≤ tri _ at hle
    omega

private def block (h j : ℕ) : ℕ := 2 ^ h + if j = 0 then 0 else 2 ^ (j - 1)

private theorem block_bounds {h j : ℕ} (hj : j ≤ h) : 2 ^ h ≤ block h j ∧ block h j < 2 ^ (h + 1) := by
  rw [block, pow_succ]
  split_ifs with hj0
  · have : 0 < (2 : ℕ) ^ h := by positivity
    omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show j - 1 < h by omega)
    exact ⟨Nat.le_add_right _ _, by omega⟩

private theorem block_strict {h j k : ℕ} (hjk : j < k) : block h j < block h k := by
  simp only [block, if_neg (show k ≠ 0 by omega), Nat.add_lt_add_iff_left]
  split_ifs with hj
  · positivity
  · exact Nat.pow_lt_pow_right (by decide) (by omega)

noncomputable def binaryEnum (i : ℕ) : ℕ := block (row i) (i - tri (row i))

private theorem binary_at {h j : ℕ} (hj : j ≤ h) : binaryEnum (tri h + j) = block h j := by
  simp [binaryEnum, row_at hj]

private theorem binary_strict : StrictMono binaryEnum := by
  intro i l hi
  have hi' := row_spec i
  have hl' := row_spec l
  have hil : row i ≤ row l := by
    by_contra! hn
    have hle := tri_strict.monotone (show row l + 1 ≤ row i by omega)
    omega
  by_cases he : row i = row l
  · have hbase : tri (row l) ≤ i := by simpa only [he] using hi'.1
    unfold binaryEnum
    rw [he]
    apply block_strict
    omega
  · have h1 := block_bounds (h := row i) (j := i - tri (row i))
      (by rw [tri_step] at hi'; omega)
    have h2 := block_bounds (h := row l) (j := l - tri (row l))
      (by rw [tri_step] at hl'; omega)
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show row i + 1 ≤ row l by omega)
    exact h1.2.trans_le (h3.trans h2.1)

private theorem binary_range (x : ℕ) :
    (weight x = 1 ∨ weight x = 2) ↔ ∃ i, binaryEnum i = x := by
  constructor
  · rintro (h | h)
    · obtain ⟨k, rfl⟩ := (one_or_two_bits x).1 h
      exact ⟨tri k + 0, by rw [binary_at (Nat.zero_le k)]; simp [block]⟩
    · obtain ⟨k, j, hj, rfl⟩ := (one_or_two_bits x).2 h
      exact ⟨tri k + (j + 1), by rw [binary_at (show j + 1 ≤ k by omega)]; simp [block]⟩
  · rintro ⟨i, rfl⟩
    have hs := row_spec i
    let j := i - tri (row i)
    have hj : j ≤ row i := by rw [tri_step] at hs; dsimp [j]; omega
    change weight (block (row i) j) = 1 ∨ weight (block (row i) j) = 2
    unfold block
    by_cases hz : j = 0
    · left; simp [hz, weight_pow]
    · right; rw [if_neg hz]; exact weight_two_pow (by omega)

theorem A048645_eq (n : ℕ) : A048645 n = binaryEnum (n - 1) := by
  exact nth_eq_enum binary_strict binary_range _

private theorem decode_tri {h j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ h + 1) :
    A209492 (tri h + j) = 2 ^ (h + 1) + 2 ^ j - 1 := by
  have hh := tri_exact h
  have h0 : tri h + j ≠ 0 := by omega
  have hsub : (h + 1) ^ 2 - (h + 1) + 2 = 2 * tri h + 2 := by
    have hn : h + 1 ≤ (h + 1) ^ 2 := by nlinarith
    have he := Nat.sub_add_cancel hn
    nlinarith
  have hsqrt : (1 + Nat.sqrt (8 * (tri h + j) - 7)) / 2 = h + 1 := by
    have hl : 2 * h + 1 ≤ Nat.sqrt (8 * (tri h + j) - 7) := by
      rw [Nat.le_sqrt']
      have hnon : 7 ≤ 8 * (tri h + j) := by omega
      have he := Nat.sub_add_cancel hnon
      nlinarith
    have hu : Nat.sqrt (8 * (tri h + j) - 7) < 2 * h + 3 := by
      rw [Nat.sqrt_lt']
      have hnon : 7 ≤ 8 * (tri h + j) := by omega
      have he := Nat.sub_add_cancel hnon
      nlinarith
    omega
  rw [A209492, if_neg h0, hsqrt]
  dsimp only
  rw [hsub]
  rw [show (2 * tri h + 2) / 2 = tri h + 1 by omega]
  rw [show tri h + j - (tri h + 1) + 1 = j by omega]

end A255264

namespace A255264
open OMA.S_oeis_a255264

/-- Positive indices enumerate the base-four strings over digits 1 and 2 in numeric order.
Index zero codes the empty string. -/
private def code : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * code (n / 2) + (n % 2 + 1)
termination_by n => n
decreasing_by omega

private theorem code_odd (n : ℕ) : code (2 * n + 1) = 4 * code n + 1 := by
  rw [code, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]

private theorem code_even (n : ℕ) : code (2 * n + 2) = 4 * code n + 2 := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, code,
    show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

private theorem code_pos (n : ℕ) (h : 0 < n) : 0 < code n := by
  cases n with
  | zero => omega
  | succ n => rw [code]; omega

private theorem code_strict : StrictMono code := by
  intro m n h
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases m with
    | zero => simpa [code] using code_pos n h
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        rw [code, code]
        rcases lt_or_eq_of_le (show m / 2 ≤ n / 2 by omega) with hlt | he
        · have hh := ih (n / 2) (by omega) hlt
          omega
        · rw [he]
          omega

private def Allowed (n : ℕ) : Prop := ∀ d ∈ Nat.digits 4 n, d = 1 ∨ d = 2

private theorem allowed_cons {q d : ℕ} (hd : d = 1 ∨ d = 2) :
    Allowed (4 * q + d) ↔ Allowed q := by
  unfold Allowed
  have hd0 : 0 < d := by omega
  have hd4 : d < 4 := by omega
  rw [Nat.digits_def' (by decide : 1 < 4) (show 0 < 4 * q + d by omega),
    show (4 * q + d) / 4 = q by omega, show (4 * q + d) % 4 = d by omega]
  constructor
  · intro h b hb
    exact h b (List.mem_cons_of_mem _ hb)
  · intro h b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact h b hb

private theorem allowed_code : ∀ n, Allowed (code n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [code, Allowed]
    | succ n =>
      rw [code, allowed_cons (show n % 2 + 1 = 1 ∨ n % 2 + 1 = 2 by omega)]
      exact ih (n / 2) (by omega)

private theorem code_surj : ∀ n, Allowed n → ∃ k, code k = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h0 : n = 0
    · exact ⟨0, by simp [code, h0]⟩
    · have hmod : n % 4 = 1 ∨ n % 4 = 2 := by
        apply hn
        rw [Nat.digits_def' (by decide : 1 < 4) (show 0 < n by omega)]
        simp
      have he : n = 4 * (n / 4) + n % 4 := by omega
      have hn' := (allowed_cons (q := n / 4) hmod).1 (he ▸ hn)
      obtain ⟨k, hk⟩ := ih (n / 4) (by omega) hn'
      rcases hmod with h | h
      · exact ⟨2 * k + 1, by rw [code_odd, hk]; omega⟩
      · exact ⟨2 * k + 2, by rw [code_even, hk]; omega⟩

private theorem A032925_eq (n : ℕ) (hn : 0 < n) : A032925 n = code n := by
  unfold A032925
  have hr : ∀ x : ℕ, (0 < x ∧ Allowed x) ↔ ∃ i, code (i + 1) = x := by
    intro x
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨k, hk⟩ := code_surj x h
      have hk0 : k ≠ 0 := by intro he; rw [he, code] at hk; omega
      exact ⟨k - 1, by rwa [show k - 1 + 1 = k by omega]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨code_pos _ (by omega), allowed_code _⟩
  change Nat.nth (fun x => 0 < x ∧ Allowed x) (n - 1) = _
  rw [nth_eq_enum (f := fun i => code (i + 1)) (by intro i j hij; apply code_strict; omega) hr]
  congr 1
  omega

private theorem ones_step (k : ℕ) : ones (k + 1) = 4 * ones k + 1 := by
  have h := ones_mul k
  have h' := ones_mul (k + 1)
  rw [pow_succ] at h'
  omega

private theorem code_ones (k : ℕ) : code (2 ^ k - 1) = ones k := by
  induction k with
  | zero => simp [code, ones]
  | succ k ih =>
    have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega,
      code_odd, ih, ones_step]

private theorem code_twos {k j : ℕ} (hj : j < k) :
    code (2 ^ k + 2 ^ j - 1) = ones k + 4 ^ j := by
  induction j generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) + 2 ^ 0 - 1 = 2 * (2 ^ k - 1) + 2 by rw [pow_succ, pow_zero]; omega,
      code_even, code_ones, ones_step, pow_zero]
    omega
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) + 2 ^ (j + 1) - 1 = 2 * (2 ^ k + 2 ^ j - 1) + 1 by
      rw [pow_succ, pow_succ]; omega, code_odd, ih (by omega), ones_step, pow_succ]
    omega

end A255264

namespace A255264
open OMA.S_oeis_a255264

theorem formula (n : ℕ) (_hn : 1 ≤ n) : a n = A032925 (A209492 (n - 1)) := by
  obtain ⟨h, hlo, hhi⟩ := tri_row (n - 1)
  let j := n - 1 - tri h
  have hj : j ≤ h := by rw [tri_step] at hhi; dsimp [j]; omega
  have he : n - 1 = tri h + j := by dsimp [j]; omega
  unfold a
  rw [A048645_eq, he, binary_at hj]
  by_cases hj0 : j = 0
  · rw [hj0]
    rw [block, if_pos (show (0 : ℕ) = 0 from rfl), Nat.add_zero, uw_pow2, Nat.add_zero]
    cases h with
    | zero =>
      norm_num [tri, A209492, ones]
      rw [A032925_eq _ (by decide), code]
      simp [code]
    | succ h =>
      simp only [Nat.add_zero]
      rw [tri_step, decode_tri (show 1 ≤ h + 1 by omega) (le_refl _)]
      have he : 2 ^ (h + 1) + 2 ^ (h + 1) - 1 = 2 ^ (h + 1 + 1) - 1 := by
        rw [pow_succ (2 : ℕ) (h + 1)]; omega
      have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < h + 1 + 1 by omega)
      simp only [pow_zero] at hpow
      rw [he, A032925_eq _ (by omega), code_ones]
  · rw [block, if_neg hj0, uw_two h (j - 1) (by omega), decode_tri (by omega : 1 ≤ j) (by omega)]
    have hk : 0 < (2 : ℕ) ^ (h + 1) := by positivity
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    rw [A032925_eq _ (by omega), code_twos (show j < h + 1 by omega), show j - 1 + 1 = j by omega]

end A255264

theorem OMA.solution : type_of% @OMA.S_oeis_a255264.main := A255264.formula

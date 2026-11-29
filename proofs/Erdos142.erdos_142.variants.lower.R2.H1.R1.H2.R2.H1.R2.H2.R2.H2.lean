import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib

/-!
# High-doubling child H2 of reduction PR #43785 (Erdős 142)

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2` from the
original PR module (head 9cc701b19fca59e9cb3389e843dd32109f1bf791).

Proof. Write `g = |A|`. Since `A + A ⊆ [2, 2N]`, the high-doubling hypothesis gives
`g^3 < |A + A|^2 < 4 N^2`.

* `N ≥ 256`: then `g^12 < 256 N^8 ≤ N^9`, so `g^4 ≤ N^3`. Behrend's bound in the form of
  @sepivip's `behrend_polynomial_cost` (k = 4) gives `g N ≤ C r(N)^2`, where `r(N)` is the
  Roth number of `range N`. @drdedge's `extract_by_reflection` turns a maximal three-free
  `S ⊆ range N` into a three-free `B ⊆ A` with `g r(N) ≤ 2 N |B|`. Together
  `g^3 ≤ 4 C N |B|^2`, which is the palette with one color and no exceptions.
* `N < 256`: a singleton with one color costs `g^3 < 4 N^2 < 1024 N`.

Credits: `behrend_polynomial_cost` is the exact Lean source of @sepivip's board note #206356
(uniform extension of #205604). `extract_by_reflection` is the exact Lean source of
@drdedge's board note #199987; `cubic_of_reflection'` and `chart_of_template'` adapt that
note's `cubic_of_reflection` and `large_free_template_chart` with an extra constant `C`.
-/

-- uses note #206356
-- uses note #199987

namespace E142HighDoubling

open Finset

/- ## @sepivip, board note #206356 (verbatim) -/

theorem behrend_polynomial_cost {a N k : ℕ} (hk : 0 < k) (hN : 0 < N)
    (ha : a^k ≤ N^(k-1)) :
    a*N ≤ ⌈Real.exp (16 * (k : ℝ))⌉₊ * (rothNumberNat N)^2 := by
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have har : (0 : ℝ) < a := by exact_mod_cast hapos
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogs := Real.log_le_log (pow_pos har k) (show (a : ℝ)^k ≤ (N : ℝ)^(k-1) by exact_mod_cast ha)
  rw [Real.log_pow, Real.log_pow] at hlogs
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hlogs
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsqrt := Real.sq_sqrt hlogN
  have hexp : Real.log (a : ℝ) + Real.log (N : ℝ) ≤
      16*(k : ℝ) + ((Real.log (N : ℝ) - 4 * Real.sqrt (Real.log N)) +
        (Real.log (N : ℝ) - 4 * Real.sqrt (Real.log N))) := by
    apply le_of_mul_le_mul_left (a := (k : ℝ)) _ hkr
    nlinarith [sq_nonneg (Real.sqrt (Real.log (N : ℝ)) - 4 * (k : ℝ))]
  have hb : Real.exp (Real.log (N : ℝ) - 4 * Real.sqrt (Real.log N)) ≤ rothNumberNat N := by
    simpa only [sub_eq_add_neg, Real.exp_add, Real.exp_log hNr, neg_mul] using
      (Behrend.roth_lower_bound (N := N))
  have hc : Real.exp (16 * (k : ℝ)) ≤ (⌈Real.exp (16 * (k : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have he := Real.exp_le_exp.mpr hexp
  rw [Real.exp_add, Real.exp_log har, Real.exp_log hNr, Real.exp_add, Real.exp_add] at he
  have hreal : (a : ℝ)*N ≤ (⌈Real.exp (16 * (k : ℝ))⌉₊ : ℝ) * (rothNumberNat N : ℝ)^2 := by
    rw [sq]
    exact he.trans (mul_le_mul hc (mul_le_mul hb hb (Real.exp_pos _).le (by positivity))
      (by positivity) (by positivity))
  exact_mod_cast hreal

/- ## @drdedge, board note #199987 (`extract_by_reflection` verbatim) -/

theorem extract_by_reflection {N : ℕ} (hN : 0 < N) (A S : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (hS : S ⊆ range N)
    (free : ∀ x d : ℕ, 0<d → x∈S → x+d∈S → x+2*d∉S) :
    ∃ B ⊆ A, (∀ x d : ℕ, 0<d → x∈B → x+d∈B → x+2*d∉B) ∧
      A.card*S.card ≤ 2*N*B.card := by
  classical
  let P := A ×ˢ S
  let f := fun p : ℕ × ℕ => p.1+p.2
  let F := fun t => P.filter (fun p => f p=t)
  let R := range (2*N)
  have maps : (P : Set (ℕ × ℕ)).MapsTo f R := by
    rintro ⟨a,s⟩ hp
    obtain ⟨ha,hs⟩ := mem_product.mp hp
    have ha' := (mem_Icc.mp (hA ha)).2
    have hs' := mem_range.mp (hS hs)
    exact mem_range.mpr (by dsimp [f]; omega)
  obtain ⟨t,ht,hmax⟩ := R.exists_max_image (fun i => (F i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  let B := (F t).image Prod.fst
  have card : B.card=(F t).card := by
    apply card_image_of_injOn
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy eq
    have hxu := (mem_filter.mp hx).2
    have hyv := (mem_filter.mp hy).2
    change x+u=t at hxu
    change y+v=t at hyv
    change x=y at eq
    have huv : u=v := by omega
    cases eq; cases huv; rfl
  have mem {x} (h : x ∈ B) : x∈A ∧ ∃ s∈S, x+s=t := by
    obtain ⟨⟨y,s⟩,hys,rfl⟩ := mem_image.mp h
    obtain ⟨hp,he⟩ := mem_filter.mp hys
    exact ⟨(mem_product.mp hp).1,s,(mem_product.mp hp).2,he⟩
  refine ⟨B,fun _ h => (mem h).1,?_,?_⟩
  · intro a d hd ha hb hc
    obtain ⟨u, hu, eu⟩ := (mem ha).2
    obtain ⟨v, hv, ev⟩ := (mem hb).2
    obtain ⟨w, hw, ew⟩ := (mem hc).2
    apply free w d hd hw
    · rwa [show w+d=v by omega]
    · rwa [show w+2*d=u by omega]
  · rw [card]
    calc
      A.card*S.card = P.card := by simp [P]
      _ = ∑ i ∈ R, (F i).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _i ∈ R, (F t).card := sum_le_sum hmax
      _ = _ := by simp [R]

/- ## Adapted from @drdedge #199987 with a constant `C` -/

theorem cubic_of_reflection' {N a s b C : ℕ} (hn : 0<N)
    (hs : a*N ≤ C*s^2) (h : a*s ≤ 2*N*b) : a^3 ≤ 4*C*N*b^2 := by
  apply Nat.le_of_mul_le_mul_left (c:=N^2) _ (Nat.pow_pos hn)
  calc
    N^2*a^3 = N*(a^2*(a*N)) := by ring
    _ ≤ N*(a^2*(C*s^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = C*N*(a*s)^2 := by ring
    _ ≤ C*N*(2*N*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = N^2*(4*C*N*b^2) := by ring

theorem chart_of_template' {N C : ℕ} (hn : 0<N) (A S : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (ha : A.Nonempty) (hS : S ⊆ range N)
    (hs : A.card*N ≤ C*S.card^2)
    (free : ∀ x d : ℕ, 0<d → x∈S → x+d∈S → x+2*d∉S) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
      (∀ x d : ℕ, 0<d → x∈B → x+d∈B → x+2*d∈B →
        c x=c (x+d) → c (x+d)=c (x+2*d) → (x,d)∈E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ 4*C*N*B.card^3 := by
  obtain ⟨B,hB,hfree,hshare⟩ := extract_by_reflection hn A S hA hS free
  have hcost := cubic_of_reflection' hn hs hshare
  have apos := Finset.card_pos.mpr ha
  have bpos : 0<B.card := by
    by_contra! hb
    rw [show B.card=0 by omega] at hcost
    have az : A.card^3=0 := Nat.le_zero.mp (by simpa using hcost)
    exact (Nat.ne_of_gt (Nat.pow_pos apos)) az
  refine ⟨B,hB,Finset.card_pos.mp bpos,1,(fun _ => 0),∅,?_,?_⟩
  · intro x d hd hx hy hz
    exact (hfree x d hd hx hy hz).elim
  · simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right B.card hcost

/- ## New glue -/

/-- `A + A ⊆ [2, 2N]`, so the sumset has fewer than `2N` elements. -/
theorem sumset_card_lt {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N := by
  have hsub : (A ×ˢ A).image (fun p => p.1 + p.2) ⊆ Icc 2 (2 * N) := by
    intro s hs
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hs
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hx' := mem_Icc.mp (hA hx)
    have hy' := mem_Icc.mp (hA hy)
    exact mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

/-- Above `N = 256`, `g^3 < 4 N^2` forces `g^4 ≤ N^3`. -/
theorem fourth_power_le {g N : ℕ} (hN : 256 ≤ N) (h : g^3 < 4*N^2) : g^4 ≤ N^3 := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have h1 : (N^3)^3 < (g^4)^3 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : (g^3)^4 < (4*N^2)^4 := Nat.pow_lt_pow_left h (by norm_num)
  have h3 : 256 * N^8 ≤ N * N^8 := Nat.mul_le_mul_right _ hN
  exact lt_irrefl ((N^3)^3) (calc
    (N^3)^3 < (g^4)^3 := h1
    _ = (g^3)^4 := by ring
    _ < (4*N^2)^4 := h2
    _ = 256 * N^8 := by ring
    _ ≤ N * N^8 := h3
    _ = (N^3)^3 := by ring)

/-- The high-doubling child H2 of PR #43785, on the PR module's own definition. -/
theorem high_doubling : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 := by
  refine ⟨4 * ⌈Real.exp (16 * ((4 : ℕ) : ℝ))⌉₊ + 1024, ?_⟩
  intro N A hN hA _ _ _ hAsq _ hhigh
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0] at hAsq; omega
    · exact h0
  have hs := sumset_card_lt hN hA
  have hg3 : A.card^3 < 4*N^2 :=
    calc A.card^3 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card^2 := hhigh
      _ ≤ (2*N)^2 := Nat.pow_le_pow_left hs.le 2
      _ = 4*N^2 := by ring
  by_cases hbig : 256 ≤ N
  · have h4 : A.card^4 ≤ N^(4-1) := fourth_power_le hbig hg3
    have hcost := behrend_polynomial_cost (by norm_num) hN h4
    obtain ⟨S, hS, hScard, hSfree⟩ := rothNumberNat_spec N
    have free : ∀ x d : ℕ, 0<d → x∈S → x+d∈S → x+2*d∉S := by
      intro x d hd hx hxd hx2d
      have := hSfree hx hxd hx2d (by omega)
      omega
    rw [← hScard] at hcost
    obtain ⟨B, hBA, hBne, q, c, E, hcov, hBcost⟩ := chart_of_template' hN A S hA hne hS hcost free
    refine ⟨B, hBA, hBne, q, c, E, hcov, hBcost.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨a, ha⟩ := hne
    refine ⟨{a}, singleton_subset_iff.mpr ha, singleton_nonempty a, 1, fun _ => 0, ∅, ?_, ?_⟩
    · intro x t ht hx hxt
      rw [mem_singleton] at hx hxt
      omega
    · have hsmall : 4*N^2 ≤ 1024*N := by
        rw [sq, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      simp only [card_singleton, card_empty, one_pow, Nat.mul_one, Nat.add_zero]
      calc A.card^3 ≤ 1024*N := by omega
        _ ≤ (4 * ⌈Real.exp (16 * ((4 : ℕ) : ℝ))⌉₊ + 1024) * N :=
          Nat.mul_le_mul_right _ (by omega)

/-- With H2 discharged, PR #43785's `main` reduces the parent large-sumset H2 to H1 alone. -/
theorem parent_of_H1 :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H1 →
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := fun h1 =>
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.main h1 high_doubling

end E142HighDoubling


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H2 :=
  E142HighDoubling.high_doubling

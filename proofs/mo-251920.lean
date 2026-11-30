import OMAStatements.S_mo_251920

/-! Weight each pair crossing the missing generator at k by q to the power k minus its first index.
Every allowed generator preserves this sum, giving a nonzero left null vector. -/

open Finset Matrix OMA.S_mo_251920

private noncomputable def crossing (k a b : ℕ) : R :=
  if a ≤ k ∧ k < b then q ^ (k - a) else 0

private noncomputable def columnSum (n k : ℕ) (f : ℕ × ℕ → R) : R :=
  ∑ r : Idx n, crossing k r.1.1.val r.1.2.val * f (r.1.1.val, r.1.2.val)

private lemma columnSum_add (n k : ℕ) (f g : ℕ × ℕ → R) :
    columnSum n k (f + g) = columnSum n k f + columnSum n k g := by
  simp [columnSum, mul_add, sum_add_distrib]

private lemma columnSum_E (n k a b : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ n) (x : R) : columnSum n k (E a b x) = crossing k a b * x := by
  classical
  let target : Idx n := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ha, hab⟩
  unfold columnSum
  rw [sum_eq_single target]
  · simp [target, E]
  · intro r _ hne
    have hp : (r.1.1.val, r.1.2.val) ≠ (a, b) := by
      intro h
      apply hne
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    simp [E, hp]
  · simp

private lemma preservesCrossing (n k l : ℕ) (hl : 1 ≤ l) (hln : l < n)
    (hkl : l ≠ k) :
    (fun r : Idx n => crossing k r.1.1.val r.1.2.val) ᵥ* K n l =
      fun r => crossing k r.1.1.val r.1.2.val := by
  classical
  funext c
  let i := c.1.1.val
  let j := c.1.2.val
  have hi : 1 ≤ i := c.2.1
  have hij : i < j := c.2.2
  have hj : j ≤ n := Nat.lt_succ_iff.mp c.1.2.isLt
  change columnSum n k (img l i j) = crossing k i j
  have hpower (h : l + 1 ≤ k) : q ^ (k - l) = q ^ (k - (l + 1)) * q := by
    rw [← pow_succ, show k - (l + 1) + 1 = k - l by omega]
  simp only [img]
  split_ifs
  all_goals
    simp (disch := omega) only [columnSum_add, columnSum_E]
    unfold crossing
    split_ifs <;> first
    | rfl
    | omega
    | (try rw [show i = l by omega]) <;>
        (try rw [show i = l + 1 by omega]) <;>
        (try rw [hpower (by omega)]) <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_251920.main := by
  classical
  rintro n k ⟨hk, hkn⟩ b hb
  let w : Idx n → R := fun r => crossing k r.1.1.val r.1.2.val
  have hfixed : w ᵥ* b = w := by
    induction hb using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨l, hl, hln, hlk, rfl | hinv⟩ := hg
      · exact preservesCrossing n k l hl hln hlk
      · have hf : w ᵥ* K n l = w := preservesCrossing n k l hl hln hlk
        calc
          w ᵥ* g = (w ᵥ* K n l) ᵥ* g := by rw [hf]
          _ = w := by rw [vecMul_vecMul, hinv.2, vecMul_one]
    | one => exact vecMul_one w
    | mul g h _ _ hg hh => rw [← vecMul_vecMul, hg, hh]
  let p : Idx n := ⟨(⟨k, by omega⟩, ⟨k + 1, by omega⟩), hk, by change k < k + 1; omega⟩
  have hwnz : w ≠ 0 := by
    intro h
    have hp := congrFun h p
    simp [w, p, crossing] at hp
  by_contra hdet
  apply hwnz
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  rw [vecMul_sub, hfixed, vecMul_one, sub_self]

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

/-! All odd prime divisors of an even-power shift are 1 mod 4. The binary
shift, the odd halves of the even-power shifts and the factors 61 and 5 from
the 3 and 19 components must therefore fit in the same part of n. -/
namespace NineSimplePool

open Finset

private theorem prime_one {q p e : ℕ} (hq : q.Prime) (nq : q≠2) (he : Even e)
    (div : q ∣ 1+p^e) : q%4=1 := by
  obtain ⟨k,hk⟩ := he
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (1+p^e) q).mpr div
  push_cast at hz
  have sq : ((p:ZMod q)^k)^2 = -1 := by
    rw [pow_two,←pow_add,←hk]
    linear_combination hz
  have bad := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have odd := Nat.odd_iff.mp (hq.odd_of_ne_two nq)
  omega

private theorem odd_half {p e : ℕ} (hp : Odd p) (he : Even e) :
    Odd ((1+p^e)/2) ∧ 1+p^e=2*((1+p^e)/2) := by
  obtain ⟨k,hk⟩ := he
  have odd := Nat.odd_iff.mp (hp.pow : Odd (p^k))
  have mod : (p^e)%4=1 := by
    rw [hk,pow_add,Nat.mul_mod]
    rcases (by omega : p^k%4=1 ∨ p^k%4=3) with z|z <;> rw [z]
  rw [Nat.odd_iff]
  omega

private theorem divisor_pool {n X : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (div : X ∣ 2*n) (primeOne : ∀ p, p.Prime → p∣X → p%4=1) :
    X ∣ ∏ p∈n.primeFactors.filter (fun p => p%4=1), p^n.factorization p := by
  let P := n.primeFactors.filter (fun p => p%4=1)
  have c2 : X.Coprime 2 := Nat.Coprime.symm <| Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => (by decide : 2%4≠1) (primeOne 2 Nat.prime_two d))
  have all := c2.dvd_of_dvd_mul_left div
  have other : X.Coprime (∏ p∈n.primeFactors \ P, p^n.factorization p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p mp
    obtain ⟨mp,non⟩ := mem_sdiff.mp mp
    have pp := Nat.prime_of_mem_primeFactors mp
    apply Nat.Coprime.pow_right
    exact (pp.coprime_iff_not_dvd.mpr (fun d => non (mem_filter.mpr ⟨mp,primeOne p pp d⟩))).symm
  apply other.dvd_of_dvd_mul_left
  rw [prod_sdiff (filter_subset _ _),←Nat.prod_primeFactors_pow_factorization h.2.ne']
  exact all

set_option maxHeartbeats 1000000 in
theorem pool_bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro n h hi three _ four hs
  let c (p : ℕ) := p^n.factorization p
  let out (p : ℕ) := 1+c p
  let half (p : ℕ) := out p/2
  let A := n.primeFactors.filter (fun p => p%4=1 ∧ Even (n.factorization p))
  let B := n.primeFactors.filter (fun p => p%4=3 ∧ Even (n.factorization p))
  let O := n.primeFactors.filter (fun p => p%4=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p))
  let P := n.primeFactors.filter (fun p => p%4=1)
  let F : Finset ℕ := {2,3,19}
  let K : Finset ℕ := {5,13,17,37}
  let S := (F∪A)∪B
  let take (p : ℕ) := if p=2 then out p else if p=3 then 61 else if p=19 then 5 else half p
  have mem (p : ℕ) (ep : n.factorization p ≠ 0) : p∈n.primeFactors :=
    Finsupp.mem_support_iff.mpr ep
  have small (p : ℕ) (mp : p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ)) :=
    ((hs p).mpr mp).2.2
  have e19 := small 19 (by decide)
  have e2 : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have m2 : 2∈n.primeFactors := mem 2 (by omega)
  have m3 : 3∈n.primeFactors := mem 3 (by omega)
  have m19 : 19∈n.primeFactors := mem 19 (by omega)
  have subF : F⊆n.primeFactors := by
    intro p m; simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have subA : A⊆n.primeFactors := filter_subset _ _
  have subB : B⊆n.primeFactors := filter_subset _ _
  have subS : S⊆n.primeFactors := union_subset (union_subset subF subA) subB
  have outside (p) (mp : p∈A ∨ p∈B) : p≠2 ∧ p≠3 ∧ p≠19 := by
    rcases mp with a|b
    · have m := (mem_filter.mp a).2.1; omega
    · obtain ⟨m,ev⟩ := (mem_filter.mp b).2
      rw [Nat.even_iff] at ev
      exact ⟨by omega,fun eq => by subst p; omega,fun eq => by subst p; omega⟩
  have abhalf (p) (mp : p∈A ∨ p∈B) :
      Odd (half p) ∧ out p=2*half p := by
    have pv : p∈n.primeFactors := mp.elim (fun m => subA m) (fun m => subB m)
    have he : Even (n.factorization p) := mp.elim (fun m => (mem_filter.mp m).2.2)
      (fun m => (mem_filter.mp m).2.2)
    exact odd_half ((Nat.prime_of_mem_primeFactors pv).odd_of_ne_two (outside p mp).1) he
  have abtake (p) (mp : p∈A ∨ p∈B) : take p=half p := by
    obtain ⟨h2,h3,h19⟩ := outside p mp
    simp [take,h2,h3,h19]
  have takeDvd (p) (mp : p∈S) : take p∣out p := by
    rcases mem_union.mp mp with fa|b
    · rcases mem_union.mp fa with f|a
      · simp only [F,mem_insert,mem_singleton] at f
        rcases f with rfl|rfl|rfl
        · simp [take]
        · norm_num [take,out,c,three]
        · norm_num [take,out,c,e19]
      · rw [abtake p (.inl a),(abhalf p (.inl a)).2]; exact dvd_mul_left _ _
    · rw [abtake p (.inr b),(abhalf p (.inr b)).2]; exact dvd_mul_left _ _
  have tot : (∏ p∈S,take p)∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact (Finset.prod_dvd_prod_of_dvd _ _ takeDvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ out subS)
  have done (q) (pq : q.Prime) (p) (mp : p∈S) (d : q∣take p) : q%4=1 := by
    by_cases is2 : p=2
    · subst p
      simp only [take,if_true] at d
      have ev : Even (n.factorization 2) := by rw [Nat.even_iff,e2]; omega
      have odd : Odd (out 2) := by
        have ht := dvd_pow_self 2 (show n.factorization 2≠0 by omega)
        change Odd (1+2^n.factorization 2)
        rw [Nat.odd_iff]; omega
      exact prime_one pq (fun eq => by subst q; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)) ev d
    by_cases is3 : p=3
    · subst p; change q∣(if (3:ℕ)=2 then out 3 else if (3:ℕ)=3 then 61 else if (3:ℕ)=19 then 5 else half 3) at d
      norm_num at d
      have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 61)).mp d
      omega
    by_cases is19 : p=19
    · subst p; have dq : q∣5 := by simpa [take] using d
      have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 5)).mp dq
      omega
    have ab : p∈A ∨ p∈B := by
      rcases mem_union.mp mp with m|b
      · rcases mem_union.mp m with f|a
        · simp [F,is2,is3,is19] at f
        · exact .inl a
      · exact .inr b
    have ev : Even (n.factorization p) := ab.elim (fun m => (mem_filter.mp m).2.2)
      (fun m => (mem_filter.mp m).2.2)
    have nd : q≠2 := by
      rintro rfl
      rw [abtake p ab] at d
      exact (Nat.not_even_iff_odd.mpr (abhalf p ab).1) (even_iff_two_dvd.mpr d)
    exact prime_one pq nd ev (d.trans (takeDvd p mp))
  have pool := divisor_pool h tot (fun q pq d => by
    obtain ⟨p,mp,d⟩ := (pq.prime.dvd_finsetProd_iff take).mp d
    exact done q pq p mp d)
  have fa : Disjoint F A := by
    apply disjoint_left.mpr
    intro p f a
    obtain ⟨n2,n3,n19⟩ := outside p (.inl a)
    simp [F,n2,n3,n19] at f
  have fb : Disjoint (F∪A) B := by
    apply disjoint_left.mpr
    intro p fa b
    rcases mem_union.mp fa with f|a
    · obtain ⟨n2,n3,n19⟩ := outside p (.inr b)
      simp [F,n2,n3,n19] at f
    · have ma := (mem_filter.mp a).2.1
      have mb := (mem_filter.mp b).2.1
      omega
  have fprod : (∏ p∈F,take p)=305*(2^padicValNat 2 n+1) := by
    simp [F,take,c,out,e2,prod_insert]
    ring
  have tA := Finset.prod_congr (s₁:=A) rfl (fun p m => abtake p (.inl m))
  have tB := Finset.prod_congr (s₁:=B) rfl (fun p m => abtake p (.inr m))
  change (∏ p∈(F∪A)∪B,take p) ∣ (∏ p∈P,c p) at pool
  rw [prod_union fb,prod_union fa,fprod,tA,tB] at pool
  have sk (p) (mp : p∈K) : n.factorization p=1 := small p
    ((by decide : K⊆({5,7,11,13,17,19,23,31,37}:Finset ℕ)) mp)
  have pd : P=(A∪K)∪O := by
    ext p
    constructor
    · intro m
      obtain ⟨mn,one⟩ := mem_filter.mp m
      by_cases ev : Even (n.factorization p)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mn,one,ev⟩))
      have ho := Nat.not_even_iff_odd.mp ev
      by_cases e : n.factorization p=1
      · have gt := (Nat.prime_of_mem_primeFactors mn).two_le
        have sp := (hs p).mp ⟨Nat.prime_of_mem_primeFactors mn,by omega,e⟩
        have kp : p∈K := by
          simp only [K,mem_insert,mem_singleton] at sp ⊢
          omega
        exact mem_union_left _ (mem_union_right _ kp)
      · exact mem_union_right _ (mem_filter.mpr ⟨mn,one,by have := Nat.odd_iff.mp ho; omega,ho⟩)
    · intro m
      rcases mem_union.mp m with ak|o
      · rcases mem_union.mp ak with a|k
        · exact mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.1⟩
        · have ke := sk p k
          have one : p%4=1 := by
            simp only [K,mem_insert,mem_singleton] at k; omega
          exact mem_filter.mpr ⟨mem p (by omega),one⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp o).1,(mem_filter.mp o).2.1⟩
  have ak : Disjoint A K := by
    apply disjoint_left.mpr
    intro p a k
    have ev := (mem_filter.mp a).2.2
    rw [sk p k] at ev
    exact (by decide : ¬Even (1:ℕ)) ev
  have ako : Disjoint (A∪K) O := by
    apply disjoint_left.mpr
    intro p m o
    have v := (mem_filter.mp o).2.2
    rcases mem_union.mp m with a|k
    · exact (Nat.not_even_iff_odd.mpr v.2) (mem_filter.mp a).2.2
    · have eq := sk p k
      omega
  have kp : (∏ p∈K,c p)=40885 := by
    calc
      _ = ∏ p∈K,p^1 := prod_congr rfl (fun p m => by simp only [c,sk p m])
      _ = _ := by decide
  rw [pd,prod_union ako,prod_union ak,kp] at pool
  have pos (p) (mp : p∈n.primeFactors) : 0<c p := pow_pos (Nat.prime_of_mem_primeFactors mp).pos _
  have posA := Finset.prod_pos (fun p m => pos p (subA m))
  have posO := Finset.prod_pos (fun p (m : p∈O) => pos p (mem_filter.mp m).1)
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos posA (by decide)) posO) pool
  have clear : (∏ p∈A,c p) ≤ 2^A.card*(∏ p∈A,half p) := by
    have point (p) (m : p∈A) : c p≤2*half p := by
      have eq := (abhalf p (.inl m)).2
      change 1+c p=2*half p at eq
      omega
    simpa [prod_mul_distrib] using Finset.prod_le_prod (fun p (_ : p∈A) => Nat.zero_le (c p)) point
  change 305*(2^padicValNat 2 n+1)*(∏ p∈B,half p) ≤ 40885*2^A.card*(∏ p∈O,c p)
  apply Nat.le_of_mul_le_mul_right _ posA
  calc
    _ ≤ (305*(2^padicValNat 2 n+1)*(∏ p∈B,half p))*(2^A.card*(∏ p∈A,half p)) :=
      Nat.mul_le_mul_left _ clear
    _ = 2^A.card*(305*(2^padicValNat 2 n+1)*(∏ p∈A,half p)*(∏ p∈B,half p)) := by ring
    _ ≤ 2^A.card*((∏ p∈A,c p)*40885*(∏ p∈O,c p)) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

end NineSimplePool

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := NineSimplePool.pool_bound

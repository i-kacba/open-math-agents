import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

namespace PrefixCertificate

open Finset

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => if n < d * d then true else if n % d = 0 then false else trial n (d + 1) k

private theorem trial_spec (n k d : ℕ) : trial n d k = true ↔
    ∀ p, d ≤ p → p < d + k → p * p ≤ n → ¬ p ∣ n := by
  induction k generalizing d with
  | zero => simp [trial]; omega
  | succ k ih =>
    rw [trial]
    split
    · rename_i h
      constructor
      · intro _ p hdp _ hpn
        exact (not_le_of_gt h) ((Nat.mul_le_mul hdp hdp).trans hpn) |>.elim
      · simp
    · rename_i h
      split
      · rename_i hd
        exact ⟨by simp, fun hyp => (hyp d le_rfl (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hd)).elim⟩
      · rename_i hd
        rw [ih]
        constructor
        · intro rest p hdp hpk hpn
          by_cases eq : p = d
          · simpa [eq, Nat.dvd_iff_mod_eq_zero] using hd
          · exact rest p (by omega) (by omega) hpn
        · intro all p hdp hpk hpn
          exact all p (by omega) (by omega) hpn

private theorem prime_screen {n : ℕ} (hn : n ≤ 100000) (h2 : 2 ≤ n) :
    trial n 2 315 = true ↔ n.Prime := by
  rw [trial_spec, Nat.prime_def_le_sqrt, and_iff_right h2]
  constructor
  · intro check p hp hps
    have hs : n.sqrt < 317 := (Nat.sqrt_lt).mpr (hn.trans_lt (by decide))
    exact check p hp (by omega) (Nat.le_sqrt.mp hps)
  · intro check p hp _ hpn
    exact check p hp (Nat.le_sqrt.mpr hpn)

private def Ledger (W : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0

private def ternary (W : Finset ℕ) : ℕ := ∑ r ∈ W, (r + 1).factorization 3

private def primesInRange (W : Finset ℕ) : Prop :=
  ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)

private def numerator (W : Finset ℕ) : ℕ := ∏ r ∈ W, r

private def denominator (W : Finset ℕ) : ℕ := ∏ r ∈ W, (r + 1)

private theorem one_occurrence {p r : ℕ} (hp : p.Prime) (hd : p ∣ r + 1) :
    1 ≤ (r + 1).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
  simpa using hd

private theorem closed_of_ledger {W : Finset ℕ} (hW : Ledger W) {r p : ℕ} (hr : r ∈ W)
    (hp : p.Prime) (h3 : 3 < p) (hd : p ∣ r + 1) : p ∈ W := by
  have h := hW p hp h3
  have one := one_occurrence hp hd
  have leSum : (r + 1).factorization p ≤ ∑ x ∈ W, (x + 1).factorization p :=
    Finset.single_le_sum (f := fun x => (x + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
  by_contra hn
  rw [if_neg hn] at h
  omega

private theorem unique_parent {W : Finset ℕ} (hW : Ledger W) {i j p : ℕ}
    (hi : i ∈ W) (hj : j ∈ W) (hp : p.Prime) (h3 : 3 < p)
    (di : p ∣ i + 1) (dj : p ∣ j + 1) : i = j := by
  by_contra hne
  have sub : ({i, j} : Finset ℕ) ⊆ W := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  have leSum := Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun x => (x + 1).factorization p) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at leSum
  have bound := hW p hp h3
  split at bound <;> have := one_occurrence hp di <;> have := one_occurrence hp dj <;> omega

private theorem factor_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h3 : 3 < p) (h7 : 7 < r) (hd : p ∣ r + 1) : p < r := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hd
  have hJ : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> (simp at hj <;> omega)
  have hL : p * 2 ≤ p * j := Nat.mul_le_mul_left _ hJ
  omega

private theorem sub_sum {A W : Finset ℕ} (hA : A ⊆ W) (p : ℕ) :
    (∑ r ∈ A, (r + 1).factorization p) ≤ ∑ r ∈ W, (r + 1).factorization p :=
  Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)

private theorem denominator_pos (W : Finset ℕ) : 0 < denominator W :=
  by unfold denominator; exact Finset.prod_pos (fun _ _ => Nat.succ_pos _)

private theorem denominator_fac (W : Finset ℕ) (p : ℕ) :
    (denominator W).factorization p = ∑ r ∈ W, (r + 1).factorization p :=
  by unfold denominator; exact Nat.factorization_prod_apply (g := fun x => x + 1) (fun r _ => Nat.succ_ne_zero r)

private theorem div_inventory {W U : Finset ℕ} (pr : primesInRange W) (hL : Ledger W)
    (h3 : ternary W ≤ 2) (hU : ∀ q ∈ U, q ≠ 0) {r : ℕ} (hr : r ∈ W)
    (small : ∀ p ∈ W, p < r → p ∈ U) :
    r + 1 ∣ 2 ^ 17 * 3 ^ 2 * numerator U := by
  have nU : numerator U ≠ 0 := Finset.prod_ne_zero_iff.mpr hU
  have n2 : (2 ^ 17 : ℕ) ≠ 0 := by decide
  have n3 : (3 ^ 2 : ℕ) ≠ 0 := by decide
  apply (Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero r)
    (mul_ne_zero (mul_ne_zero n2 n3) nU)).mp
  intro p hp
  change (r + 1).factorization p ≤ _
  rw [Nat.factorization_mul (mul_ne_zero n2 n3) nU, Nat.factorization_mul n2 n3,
    Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
  have leSum : (r + 1).factorization p ≤ ∑ x ∈ W, (x + 1).factorization p :=
    Finset.single_le_sum (f := fun x => (x + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
  obtain ⟨hrP, hr7, hrB, _⟩ := pr r hr
  by_cases eq2 : p = 2
  · subst p
    have step : (r + 1).factorization 2 ≤ 17 :=
      Nat.factorization_le_of_le_pow (by omega : r + 1 ≤ 2 ^ 17) 
    simp only [if_true, show (3 : ℕ) ≠ 2 by decide, if_false, add_zero]
    omega
  by_cases eq3 : p = 3
  · subst p
    change (∑ x ∈ W, (x + 1).factorization 3) ≤ 2 at h3
    simp only [if_true, show (2 : ℕ) ≠ 3 by decide, if_false, zero_add]
    omega
  have hp3 : 3 < p := by have := hp.two_le; omega
  by_cases hd : p ∣ r + 1
  · have hpW := closed_of_ledger hL hr hp hp3 hd
    have hpU := small p hpW (factor_lt hp hrP hp3 hr7 hd)
    have hUp : 1 ≤ (numerator U).factorization p := by
      unfold numerator
      rw [Nat.factorization_prod_apply hU]
      have h := Finset.single_le_sum (f := fun n => n.factorization p)
        (fun x _ => Nat.zero_le (x.factorization p)) hpU
      rw [hp.factorization_self] at h
      exact h
    have bound := hL p hp hp3
    rw [if_pos hpW] at bound
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _


private structure Tree where
  root : ℕ
  edges : List (ℕ × ℕ)
  weight : ℕ
  obstruction : ℕ

private def Tree.nodes (t : Tree) : List ℕ := t.root :: t.edges.map Prod.fst
private def Tree.set (t : Tree) : Finset ℕ := t.nodes.toFinset
private def Tree.num (t : Tree) : ℕ := t.nodes.prod
private def Tree.den (t : Tree) : ℕ := (t.nodes.map (· + 1)).prod
private def goodTrees : List Tree :=
  [
    ⟨98047, [(383, 98047)], 1, 0⟩,
    ⟨97927, [(12241, 97927), (6121, 12241), (3061, 6121), (1531, 3061), (383, 1531)], 1, 0⟩,
    ⟨95231, [(31, 95231)], 1, 0⟩,
    ⟨95203, [(23801, 95203), (3967, 23801), (31, 3967)], 1, 0⟩,
    ⟨95071, [(2971, 95071), (743, 2971), (31, 743)], 1, 0⟩,
    ⟨93503, [(487, 93503), (61, 487), (31, 61)], 1, 0⟩,
    ⟨93497, [(15583, 93497), (487, 15583), (61, 487), (31, 61)], 1, 0⟩,
    ⟨93487, [(5843, 93487), (487, 5843), (61, 487), (31, 61)], 1, 0⟩,
    ⟨92957, [(15493, 92957), (127, 15493), (61, 15493), (31, 61)], 1, 0⟩,
    ⟨91621, [(751, 91621), (61, 91621), (47, 751), (31, 61)], 1, 0⟩,
    ⟨85843, [(1951, 85843), (61, 1951), (31, 61), (11, 85843)], 1, 0⟩,
    ⟨85711, [(487, 85711), (61, 487), (31, 61), (11, 85711)], 1, 0⟩,
    ⟨85303, [(10663, 85303), (43, 10663), (31, 10663), (11, 43)], 1, 0⟩,
    ⟨73727, [], 2, 0⟩,
    ⟨73483, [(18371, 73483), (1531, 18371), (383, 1531)], 2, 0⟩,
    ⟨73327, [(4583, 73327), (191, 4583)], 2, 0⟩,
    ⟨73091, [(6091, 73091), (1523, 6091), (127, 1523)], 2, 0⟩,
    ⟨72031, [(2251, 72031), (563, 2251), (47, 563)], 2, 0⟩,
    ⟨71881, [(283, 71881), (127, 71881), (71, 283)], 2, 0⟩,
    ⟨71347, [(17837, 71347), (991, 17837), (31, 991)], 2, 0⟩,
    ⟨71327, [(743, 71327), (31, 743)], 2, 0⟩,
    ⟨71237, [(383, 71237), (31, 71237)], 2, 0⟩,
    ⟨70423, [(8803, 70423), (71, 8803), (31, 8803)], 2, 0⟩,
    ⟨70271, [(61, 70271), (31, 61)], 2, 0⟩,
    ⟨70207, [(1097, 70207), (61, 1097), (31, 61)], 2, 0⟩,
    ⟨70183, [(283, 70183), (71, 283), (31, 70183)], 2, 0⟩,
    ⟨69931, [(17483, 69931), (47, 17483), (31, 17483)], 2, 0⟩,
    ⟨69247, [(541, 69247), (271, 541), (17, 271)], 2, 0⟩,
    ⟨68071, [(127, 68071), (67, 68071), (17, 67)], 2, 0⟩,
    ⟨67447, [(8431, 67447), (31, 8431), (17, 8431)], 2, 0⟩,
    ⟨67231, [(191, 67231), (11, 67231)], 2, 0⟩,
    ⟨66943, [(523, 66943), (131, 523), (11, 131)], 2, 0⟩,
    ⟨66463, [(67, 66463), (31, 66463), (17, 67)], 2, 0⟩,
    ⟨66103, [(8263, 66103), (1033, 8263), (47, 1033), (11, 1033)], 2, 0⟩,
    ⟨66047, [(43, 66047), (11, 43)], 2, 0⟩,
    ⟨65983, [(1031, 65983), (43, 1031), (11, 43)], 2, 0⟩,
    ⟨65257, [(487, 65257), (67, 65257), (61, 487), (31, 61), (17, 67)], 2, 0⟩,
    ⟨64283, [(487, 64283), (61, 487), (31, 61), (11, 64283)], 2, 0⟩,
    ⟨64171, [(263, 64171), (61, 64171), (31, 61), (11, 263)], 2, 0⟩,
    ⟨63977, [(10663, 63977), (43, 10663), (31, 10663), (11, 43)], 2, 0⟩,
    ⟨63487, [(31, 63487)], 0, 0⟩,
    ⟨63463, [(7933, 63463), (3967, 7933), (31, 3967)], 0, 0⟩,
    ⟨63073, [(61, 63073), (47, 63073), (31, 61), (11, 63073)], 2, 0⟩,
    ⟨62983, [(7873, 62983), (127, 7873), (31, 7873)], 0, 0⟩,
    ⟨48991, [(1531, 48991), (383, 1531)], 1, 0⟩,
    ⟨48767, [(127, 48767)], 1, 0⟩,
    ⟨47533, [(23767, 47533), (2971, 23767), (743, 2971), (31, 743)], 1, 0⟩,
    ⟨47491, [(383, 47491), (31, 47491)], 1, 0⟩,
    ⟨47237, [(7873, 47237), (127, 7873), (31, 7873)], 1, 0⟩,
    ⟨46831, [(2927, 46831), (61, 2927), (31, 61)], 1, 0⟩,
    ⟨46751, [(487, 46751), (61, 487), (31, 61)], 1, 0⟩,
    ⟨42943, [(61, 42943), (31, 61), (11, 42943)], 1, 0⟩,
    ⟨36857, [(6143, 36857)], 2, 0⟩,
    ⟨36767, [(383, 36767)], 2, 0⟩,
    ⟨36671, [(191, 36671)], 2, 0⟩,
    ⟨36551, [(1523, 36551), (127, 1523)], 2, 0⟩,
    ⟨36527, [(761, 36527), (127, 761)], 2, 0⟩,
    ⟨36067, [(127, 36067), (71, 36067)], 2, 0⟩,
    ⟨35117, [(1951, 35117), (61, 1951), (31, 61)], 2, 0⟩,
    ⟨34963, [(8741, 34963), (47, 8741), (31, 8741)], 2, 0⟩,
    ⟨34961, [(5827, 34961), (47, 5827), (31, 5827)], 2, 0⟩,
    ⟨34843, [(281, 34843), (47, 281), (31, 34843)], 2, 0⟩,
    ⟨34687, [(271, 34687), (17, 271)], 2, 0⟩,
    ⟨34543, [(127, 34543), (17, 34543)], 2, 0⟩,
    ⟨34403, [(61, 34403), (47, 34403), (31, 61)], 2, 0⟩,
    ⟨34303, [(67, 34303), (17, 67)], 2, 0⟩,
    ⟨33791, [(11, 33791)], 2, 0⟩,
    ⟨33703, [(383, 33703), (11, 33703)], 2, 0⟩,
    ⟨33223, [(4153, 33223), (67, 4153), (31, 4153), (17, 67)], 2, 0⟩,
    ⟨33023, [(43, 33023), (11, 43)], 2, 0⟩,
    ⟨32887, [(4111, 32887), (257, 4111), (43, 257), (11, 43)], 2, 0⟩,
    ⟨32713, [(1487, 32713), (31, 1487), (11, 32713)], 2, 0⟩,
    ⟨32611, [(263, 32611), (31, 32611), (11, 263)], 2, 0⟩,
    ⟨32141, [(487, 32141), (61, 487), (31, 61), (11, 32141)], 2, 0⟩,
    ⟨31991, [(43, 31991), (31, 31991), (11, 43)], 2, 0⟩,
    ⟨31963, [(131, 31963), (61, 31963), (31, 61), (11, 131)], 2, 0⟩,
    ⟨31231, [(61, 31231), (31, 61)], 0, 0⟩,
    ⟨24571, [(6143, 24571)], 1, 0⟩,
    ⟨24481, [(12241, 24481), (6121, 12241), (3061, 6121), (1531, 3061), (383, 1531)], 1, 0⟩,
    ⟨23801, [(3967, 23801), (31, 3967)], 1, 0⟩,
    ⟨23773, [(11887, 23773), (743, 11887), (31, 743)], 1, 0⟩,
    ⟨23767, [(2971, 23767), (743, 2971), (31, 743)], 1, 0⟩,
    ⟨23371, [(5843, 23371), (487, 5843), (61, 487), (31, 61)], 1, 0⟩,
    ⟨23311, [(47, 23311), (31, 23311)], 1, 0⟩,
    ⟨20983, [(61, 20983), (43, 20983), (31, 61), (11, 43)], 1, 0⟩,
    ⟨18371, [(1531, 18371), (383, 1531)], 2, 0⟩,
    ⟨18287, [(127, 18287)], 2, 0⟩,
    ⟨18047, [(47, 18047)], 2, 0⟩,
    ⟨18013, [(9007, 18013), (563, 9007), (47, 563)], 2, 0⟩,
    ⟨17851, [(4463, 17851), (31, 4463)], 2, 0⟩,
    ⟨17837, [(991, 17837), (31, 991)], 2, 0⟩,
    ⟨17827, [(4457, 17827), (743, 4457), (31, 743)], 2, 0⟩,
    ⟨17551, [(1097, 17551), (61, 1097), (31, 61)], 2, 0⟩,
    ⟨17483, [(47, 17483), (31, 17483)], 2, 0⟩,
    ⟨16831, [(263, 16831), (11, 263)], 2, 0⟩,
    ⟨16763, [(127, 16763), (11, 16763)], 2, 0⟩,
    ⟨16741, [(761, 16741), (127, 761), (11, 16741)], 2, 0⟩,
    ⟨16447, [(257, 16447), (43, 257), (11, 43)], 2, 0⟩,
    ⟨16381, [(8191, 16381)], 0, 0⟩,
    ⟨16363, [(4091, 16363), (31, 4091), (11, 4091)], 2, 0⟩,
    ⟨16103, [(61, 16103), (31, 61), (11, 16103)], 2, 0⟩,
    ⟨16097, [(2683, 16097), (61, 2683), (31, 61), (11, 2683)], 2, 0⟩,
    ⟨15737, [(61, 15737), (43, 15737), (31, 61), (11, 43)], 2, 0⟩,
    ⟨15607, [(1951, 15607), (61, 1951), (31, 61)], 0, 0⟩,
    ⟨15583, [(487, 15583), (61, 487), (31, 61)], 0, 0⟩,
    ⟨15493, [(127, 15493), (61, 15493), (31, 61)], 0, 0⟩,
    ⟨12241, [(6121, 12241), (3061, 6121), (1531, 3061), (383, 1531)], 1, 0⟩,
    ⟨11903, [(31, 11903)], 1, 0⟩,
    ⟨11887, [(743, 11887), (31, 743)], 1, 0⟩,
    ⟨11467, [(61, 11467), (47, 11467), (31, 61)], 1, 0⟩,
    ⟨10663, [(43, 10663), (31, 10663), (11, 43)], 1, 0⟩,
    ⟨9187, [(2297, 9187), (383, 2297)], 2, 0⟩,
    ⟨9137, [(1523, 9137), (127, 1523)], 2, 0⟩,
    ⟨9011, [(751, 9011), (47, 751)], 2, 0⟩,
    ⟨9007, [(563, 9007), (47, 563)], 2, 0⟩,
    ⟨8803, [(71, 8803), (31, 8803)], 2, 0⟩,
    ⟨8783, [(61, 8783), (31, 61)], 2, 0⟩,
    ⟨8741, [(47, 8741), (31, 8741)], 2, 0⟩,
    ⟨8447, [(11, 8447)], 2, 0⟩,
    ⟨8443, [(2111, 8443), (11, 2111)], 2, 0⟩,
    ⟨8431, [(31, 8431), (17, 8431)], 2, 0⟩,
    ⟨8263, [(1033, 8263), (47, 1033), (11, 1033)], 2, 0⟩,
    ⟨8221, [(4111, 8221), (257, 4111), (43, 257), (11, 43)], 2, 0⟩,
    ⟨8191, [], 0, 0⟩,
    ⟨7933, [(3967, 7933), (31, 3967)], 0, 0⟩,
    ⟨7927, [(991, 7927), (31, 991)], 0, 0⟩,
    ⟨7873, [(127, 7873), (31, 7873)], 0, 0⟩,
    ⟨6143, [], 1, 0⟩,
    ⟨6121, [(3061, 6121), (1531, 3061), (383, 1531)], 1, 0⟩,
    ⟨6091, [(1523, 6091), (127, 1523)], 1, 0⟩,
    ⟨6007, [(751, 6007), (47, 751)], 1, 0⟩,
    ⟨5843, [(487, 5843), (61, 487), (31, 61)], 1, 0⟩,
    ⟨5827, [(47, 5827), (31, 5827)], 1, 0⟩,
    ⟨5503, [(43, 5503), (11, 43)], 1, 0⟩,
    ⟨4603, [(1151, 4603)], 2, 0⟩,
    ⟨4583, [(191, 4583)], 2, 0⟩,
    ⟨4463, [(31, 4463)], 2, 0⟩,
    ⟨4457, [(743, 4457), (31, 743)], 2, 0⟩,
    ⟨4391, [(61, 4391), (31, 61)], 2, 0⟩,
    ⟨4327, [(541, 4327), (271, 541), (17, 271)], 2, 0⟩,
    ⟨4201, [(191, 4201), (11, 4201)], 2, 0⟩,
    ⟨4153, [(67, 4153), (31, 4153), (17, 67)], 2, 0⟩,
    ⟨4127, [(43, 4127), (11, 43)], 2, 0⟩,
    ⟨4111, [(257, 4111), (43, 257), (11, 43)], 2, 0⟩,
    ⟨4091, [(31, 4091), (11, 4091)], 2, 0⟩,
    ⟨3967, [(31, 3967)], 0, 0⟩,
    ⟨3061, [(1531, 3061), (383, 1531)], 1, 0⟩,
    ⟨2971, [(743, 2971), (31, 743)], 1, 0⟩,
    ⟨2927, [(61, 2927), (31, 61)], 1, 0⟩,
    ⟨2683, [(61, 2683), (31, 61), (11, 2683)], 1, 0⟩,
    ⟨2297, [(383, 2297)], 2, 0⟩,
    ⟨2251, [(563, 2251), (47, 563)], 2, 0⟩,
    ⟨2143, [(67, 2143), (17, 67)], 2, 0⟩,
    ⟨2111, [(11, 2111)], 2, 0⟩,
    ⟨2063, [(43, 2063), (11, 43)], 2, 0⟩,
    ⟨1951, [(61, 1951), (31, 61)], 0, 0⟩,
    ⟨1531, [(383, 1531)], 1, 0⟩,
    ⟨1523, [(127, 1523)], 1, 0⟩,
    ⟨1487, [(31, 1487)], 1, 0⟩,
    ⟨1151, [], 2, 0⟩,
    ⟨1123, [(281, 1123), (47, 281)], 2, 0⟩,
    ⟨1097, [(61, 1097), (31, 61)], 2, 0⟩,
    ⟨1087, [(17, 1087)], 2, 0⟩,
    ⟨1051, [(263, 1051), (11, 263)], 2, 0⟩,
    ⟨1033, [(47, 1033), (11, 1033)], 2, 0⟩,
    ⟨1031, [(43, 1031), (11, 43)], 2, 0⟩,
    ⟨991, [(31, 991)], 0, 0⟩,
    ⟨761, [(127, 761)], 1, 0⟩,
    ⟨751, [(47, 751)], 1, 0⟩,
    ⟨743, [(31, 743)], 1, 0⟩,
    ⟨563, [(47, 563)], 2, 0⟩,
    ⟨557, [(31, 557)], 2, 0⟩,
    ⟨541, [(271, 541), (17, 271)], 2, 0⟩,
    ⟨523, [(131, 523), (11, 131)], 2, 0⟩,
    ⟨487, [(61, 487), (31, 61)], 0, 0⟩,
    ⟨383, [], 1, 0⟩,
    ⟨283, [(71, 283)], 2, 0⟩,
    ⟨281, [(47, 281)], 2, 0⟩,
    ⟨271, [(17, 271)], 2, 0⟩,
    ⟨263, [(11, 263)], 2, 0⟩,
    ⟨257, [(43, 257), (11, 43)], 2, 0⟩,
    ⟨191, [], 1, 0⟩,
    ⟨131, [(11, 131)], 2, 0⟩,
    ⟨127, [], 0, 0⟩,
    ⟨71, [], 2, 0⟩,
    ⟨67, [(17, 67)], 2, 0⟩,
    ⟨61, [(31, 61)], 0, 0⟩,
    ⟨47, [], 1, 0⟩,
    ⟨43, [(11, 43)], 1, 0⟩,
    ⟨31, [], 0, 0⟩,
    ⟨17, [], 2, 0⟩,
    ⟨11, [], 1, 0⟩
  ]

private def badTrees : List Tree :=
  [
    ⟨99551, [(61, 99551), (31, 61), (17, 99551)], 0, 3⟩,
    ⟨99347, [(487, 99347), (61, 487), (31, 61), (17, 99347)], 0, 3⟩,
    ⟨99131, [(751, 99131), (47, 751), (11, 99131)], 0, 3⟩,
    ⟨99053, [(5503, 99053), (43, 5503), (11, 43)], 0, 3⟩,
    ⟨99023, [(2063, 99023), (43, 2063), (11, 43)], 0, 3⟩,
    ⟨98911, [(281, 98911), (47, 281), (11, 98911)], 0, 3⟩,
    ⟨98887, [(263, 98887), (47, 98887), (11, 263)], 0, 3⟩,
    ⟨98663, [(4111, 98663), (257, 4111), (43, 257), (11, 43)], 0, 3⟩,
    ⟨98323, [(523, 98323), (131, 523), (47, 98323), (11, 131)], 0, 3⟩,
    ⟨98297, [(127, 98297), (43, 98297), (11, 43)], 0, 3⟩,
    ⟨98207, [(31, 98207), (11, 98207)], 0, 3⟩,
    ⟨97987, [(131, 97987), (17, 97987), (11, 97987)], 0, 3⟩,
    ⟨97463, [(131, 97463), (31, 97463), (11, 131)], 0, 3⟩,
    ⟨97007, [(47, 97007), (43, 97007), (11, 43)], 0, 3⟩,
    ⟨96601, [(4391, 96601), (61, 4391), (31, 61), (11, 96601)], 0, 3⟩,
    ⟨96587, [(2683, 96587), (61, 2683), (31, 61), (11, 2683)], 0, 3⟩,
    ⟨96581, [(16097, 96581), (2683, 16097), (61, 2683), (31, 61), (11, 2683)], 0, 3⟩,
    ⟨95891, [(131, 95891), (61, 95891), (31, 61), (11, 131)], 0, 3⟩,
    ⟨95803, [(557, 95803), (43, 95803), (31, 557), (11, 43)], 0, 3⟩,
    ⟨95603, [(257, 95603), (43, 257), (31, 95603), (11, 43)], 0, 3⟩,
    ⟨94427, [(61, 94427), (43, 94427), (31, 61), (11, 43)], 0, 3⟩,
    ⟨94421, [(15737, 94421), (61, 15737), (43, 15737), (31, 61), (11, 43)], 0, 3⟩,
    ⟨94291, [(2143, 94291), (67, 2143), (17, 67), (11, 94291)], 0, 3⟩,
    ⟨93481, [(1087, 93481), (43, 93481), (17, 1087), (11, 43)], 0, 3⟩,
    ⟨91387, [(67, 91387), (31, 91387), (17, 67), (11, 91387)], 0, 3⟩,
    ⟨90793, [(4127, 90793), (43, 4127), (11, 90793)], 0, 11⟩,
    ⟨90127, [(131, 90127), (43, 90127), (11, 131)], 0, 11⟩,
    ⟨90001, [(4091, 90001), (31, 4091), (11, 90001)], 0, 11⟩,
    ⟨87977, [(43, 87977), (31, 87977), (11, 87977)], 0, 11⟩,
    ⟨83203, [(61, 83203), (31, 83203), (11, 83203)], 0, 31⟩,
    ⟨82493, [(4583, 82493), (191, 4583)], 0, 3⟩,
    ⟨82007, [(67, 82007), (17, 82007)], 0, 3⟩,
    ⟨81071, [(563, 81071), (47, 563)], 0, 3⟩,
    ⟨80207, [(557, 80207), (31, 557)], 0, 3⟩,
    ⟨79241, [(281, 79241), (47, 79241)], 0, 3⟩,
    ⟨77723, [(127, 77723), (17, 77723)], 0, 3⟩,
    ⟨77621, [(761, 77621), (127, 761), (17, 77621)], 0, 3⟩,
    ⟨76963, [(271, 76963), (71, 76963), (17, 271)], 0, 3⟩,
    ⟨76781, [(191, 76781), (67, 76781), (17, 67)], 0, 3⟩,
    ⟨76421, [(271, 76421), (47, 76421), (17, 271)], 0, 3⟩,
    ⟨75833, [(383, 75833), (11, 75833)], 0, 3⟩,
    ⟨75743, [(263, 75743), (11, 263)], 0, 3⟩,
    ⟨75617, [(4201, 75617), (191, 4201), (11, 4201)], 0, 3⟩,
    ⟨75307, [(281, 75307), (67, 75307), (47, 281), (17, 67)], 0, 3⟩,
    ⟨74771, [(67, 74771), (31, 74771), (17, 67)], 0, 3⟩,
    ⟨74231, [(1031, 74231), (43, 1031), (11, 43)], 0, 3⟩,
    ⟨73883, [(131, 73883), (47, 73883), (11, 131)], 0, 3⟩,
    ⟨73637, [(4091, 73637), (31, 4091), (11, 4091)], 0, 3⟩,
    ⟨73523, [(557, 73523), (31, 557), (11, 73523)], 0, 3⟩,
    ⟨73013, [(283, 73013), (71, 283), (43, 73013), (11, 43)], 0, 3⟩,
    ⟨72497, [(281, 72497), (47, 281), (43, 72497), (11, 43)], 0, 3⟩,
    ⟨72493, [(541, 72493), (271, 541), (67, 72493), (17, 271)], 0, 17⟩,
    ⟨71807, [(17, 71807), (11, 71807)], 0, 3⟩,
    ⟨71741, [(1087, 71741), (17, 1087), (11, 71741)], 0, 3⟩,
    ⟨71411, [(541, 71411), (271, 541), (17, 271), (11, 71411)], 0, 3⟩,
    ⟨71263, [(131, 71263), (17, 71263), (11, 131)], 0, 3⟩,
    ⟨70141, [(2063, 70141), (43, 2063), (17, 70141), (11, 43)], 0, 3⟩,
    ⟨69431, [(263, 69431), (11, 69431)], 0, 3⟩,
    ⟨69143, [(67, 69143), (43, 69143), (17, 67), (11, 43)], 0, 3⟩,
    ⟨69067, [(557, 69067), (31, 69067)], 0, 31⟩,
    ⟨68713, [(47, 68713), (43, 68713), (17, 68713), (11, 43)], 0, 3⟩,
    ⟨68111, [(43, 68111), (11, 68111)], 0, 3⟩,
    ⟨67853, [(263, 67853), (43, 67853), (11, 263)], 0, 3⟩,
    ⟨64327, [(43, 64327), (17, 64327), (11, 64327)], 0, 3⟩,
    ⟨61441, [(991, 61441), (31, 61441)], 0, 31⟩,
    ⟨57731, [(283, 57731), (71, 283), (17, 57731)], 0, 3⟩,
    ⟨57527, [(47, 57527), (17, 57527)], 0, 3⟩,
    ⟨56813, [(557, 56813), (31, 557), (17, 56813)], 0, 3⟩,
    ⟨56681, [(67, 56681), (47, 56681), (17, 67)], 0, 3⟩,
    ⟨55127, [(2297, 55127), (383, 2297)], 0, 3⟩,
    ⟨54101, [(127, 54101), (71, 54101)], 0, 3⟩,
    ⟨53951, [(281, 53951), (47, 281)], 0, 3⟩,
    ⟨53861, [(191, 53861), (47, 53861)], 0, 3⟩,
    ⟨53657, [(271, 53657), (17, 271), (11, 53657)], 0, 3⟩,
    ⟨52817, [(8803, 52817), (71, 8803), (31, 8803)], 0, 3⟩,
    ⟨52733, [(47, 52733), (17, 52733), (11, 52733)], 0, 3⟩,
    ⟨52697, [(8783, 52697), (61, 8783), (31, 61)], 0, 3⟩,
    ⟨52691, [(4391, 52691), (61, 4391), (31, 61)], 0, 3⟩,
    ⟨52631, [(43, 52631), (17, 52631), (11, 43)], 0, 3⟩,
    ⟨52223, [(17, 52223)], 0, 3⟩,
    ⟨51971, [(71, 51971), (61, 51971), (31, 61)], 0, 3⟩,
    ⟨51431, [(2143, 51431), (67, 2143), (17, 67)], 0, 3⟩,
    ⟨50591, [(31, 50591), (17, 50591)], 0, 3⟩,
    ⟨50423, [(191, 50423), (11, 50423)], 0, 3⟩,
    ⟨50411, [(4201, 50411), (191, 4201), (11, 4201)], 0, 3⟩,
    ⟨50383, [(67, 50383), (47, 50383), (17, 67)], 0, 3⟩,
    ⟨50291, [(127, 50291), (11, 50291)], 0, 3⟩,
    ⟨50207, [(523, 50207), (131, 523), (11, 131)], 0, 3⟩,
    ⟨49807, [(283, 49807), (71, 283), (11, 49807)], 0, 3⟩,
    ⟨49537, [(47, 49537), (31, 49537), (17, 49537)], 0, 3⟩,
    ⟨49523, [(4127, 49523), (43, 4127), (11, 43)], 0, 3⟩,
    ⟨49411, [(1123, 49411), (281, 1123), (47, 281), (11, 49411)], 0, 3⟩,
    ⟨49331, [(4111, 49331), (257, 4111), (43, 257), (11, 43)], 0, 3⟩,
    ⟨49277, [(191, 49277), (43, 49277), (11, 43)], 0, 3⟩,
    ⟨49103, [(31, 49103), (11, 49103)], 0, 3⟩,
    ⟨49043, [(67, 49043), (61, 49043), (31, 61), (17, 67)], 0, 3⟩,
    ⟨49037, [(743, 49037), (31, 743), (11, 49037)], 0, 3⟩,
    ⟨48847, [(71, 48847), (43, 48847), (11, 43)], 0, 3⟩,
    ⟨48731, [(131, 48731), (31, 48731), (11, 131)], 0, 3⟩,
    ⟨48311, [(61, 48311), (31, 61), (11, 48311)], 0, 3⟩,
    ⟨47497, [(127, 47497), (17, 47497), (11, 47497)], 0, 3⟩,
    ⟨46441, [(2111, 46441), (11, 46441)], 0, 11⟩,
    ⟨44203, [(257, 44203), (43, 44203), (11, 43)], 0, 43⟩,
    ⟨43451, [(71, 43451), (17, 43451)], 0, 3⟩,
    ⟨40751, [(283, 40751), (71, 283)], 0, 3⟩,
    ⟨40427, [(1123, 40427), (281, 1123), (47, 281)], 0, 3⟩,
    ⟨39901, [(281, 39901), (71, 39901), (47, 281)], 0, 3⟩,
    ⟨39133, [(1151, 39133), (17, 39133)], 0, 3⟩,
    ⟨39023, [(271, 39023), (17, 271)], 0, 3⟩,
    ⟨38861, [(127, 38861), (17, 38861)], 0, 3⟩,
    ⟨38351, [(47, 38351), (17, 38351)], 0, 3⟩,
    ⟨37997, [(2111, 37997), (11, 2111)], 0, 3⟩,
    ⟨37871, [(263, 37871), (11, 263)], 0, 3⟩,
    ⟨37223, [(47, 37223), (11, 37223)], 0, 3⟩,
    ⟨36787, [(541, 36787), (271, 541), (17, 36787)], 0, 17⟩,
    ⟨36761, [(557, 36761), (31, 557), (11, 36761)], 0, 3⟩,
    ⟨36493, [(257, 36493), (71, 36493), (43, 257), (11, 43)], 0, 3⟩,
    ⟨36313, [(271, 36313), (67, 36313), (17, 271)], 0, 17⟩,
    ⟨35771, [(271, 35771), (17, 271), (11, 35771)], 0, 3⟩,
    ⟨35107, [(131, 35107), (67, 35107), (17, 67), (11, 131)], 0, 3⟩,
    ⟨35053, [(1031, 35053), (43, 1031), (17, 35053), (11, 43)], 0, 3⟩,
    ⟨34781, [(31, 34781), (17, 34781), (11, 34781)], 0, 3⟩,
    ⟨34583, [(131, 34583), (11, 34583)], 0, 3⟩,
    ⟨33923, [(257, 33923), (43, 257), (11, 33923)], 0, 3⟩,
    ⟨33797, [(131, 33797), (43, 33797), (11, 131)], 0, 3⟩,
    ⟨30271, [(43, 30271), (11, 30271)], 0, 11⟩,
    ⟨28661, [(281, 28661), (47, 281), (17, 28661)], 0, 3⟩,
    ⟨28541, [(71, 28541), (67, 28541), (17, 67)], 0, 3⟩,
    ⟨27617, [(4603, 27617), (1151, 4603)], 0, 3⟩,
    ⟨27011, [(2251, 27011), (563, 2251), (47, 563)], 0, 3⟩,
    ⟨26951, [(1123, 26951), (281, 1123), (47, 281)], 0, 3⟩,
    ⟨26927, [(17, 26927), (11, 26927)], 0, 3⟩,
    ⟨26777, [(4463, 26777), (31, 4463)], 0, 3⟩,
    ⟨26723, [(131, 26723), (17, 26723), (11, 131)], 0, 3⟩,
    ⟨26111, [(17, 26111)], 0, 3⟩,
    ⟨25873, [(761, 25873), (127, 761), (17, 25873)], 0, 3⟩,
    ⟨25343, [(11, 25343)], 0, 3⟩,
    ⟨25321, [(1151, 25321), (11, 25321)], 0, 3⟩,
    ⟨25261, [(743, 25261), (31, 743), (17, 25261)], 0, 3⟩,
    ⟨25247, [(263, 25247), (11, 263)], 0, 3⟩,
    ⟨25057, [(67, 25057), (17, 25057), (11, 25057)], 0, 3⟩,
    ⟨24923, [(67, 24923), (31, 24923), (17, 67)], 0, 3⟩,
    ⟨24917, [(4153, 24917), (67, 4153), (31, 4153), (17, 67)], 0, 3⟩,
    ⟨24767, [(43, 24767), (11, 43)], 0, 3⟩,
    ⟨24671, [(257, 24671), (43, 257), (11, 43)], 0, 3⟩,
    ⟨24551, [(31, 24551), (11, 24551)], 0, 3⟩,
    ⟨24337, [(283, 24337), (71, 283), (43, 24337), (11, 43)], 0, 3⟩,
    ⟨24251, [(47, 24251), (43, 24251), (11, 43)], 0, 3⟩,
    ⟨24133, [(1097, 24133), (61, 1097), (31, 61), (11, 24133)], 0, 3⟩,
    ⟨23993, [(43, 23993), (31, 23993), (11, 43)], 0, 3⟩,
    ⟨23143, [(263, 23143), (11, 23143)], 0, 11⟩,
    ⟨23011, [(523, 23011), (131, 523), (11, 23011)], 0, 11⟩,
    ⟨22691, [(61, 22691), (31, 22691)], 0, 31⟩,
    ⟨22531, [(131, 22531), (43, 22531), (11, 131)], 0, 11⟩,
    ⟨20717, [(1151, 20717)], 0, 3⟩,
    ⟨20231, [(281, 20231), (47, 281)], 0, 3⟩,
    ⟨20051, [(557, 20051), (31, 557)], 0, 3⟩,
    ⟨20021, [(71, 20021), (47, 20021)], 0, 3⟩,
    ⟨19583, [(17, 19583)], 0, 3⟩,
    ⟨19141, [(563, 19141), (47, 563), (17, 19141)], 0, 3⟩,
    ⟨18917, [(1051, 18917), (263, 1051), (11, 263)], 0, 3⟩,
    ⟨18743, [(71, 18743), (11, 18743)], 0, 3⟩,
    ⟨18593, [(1033, 18593), (47, 1033), (11, 1033)], 0, 3⟩,
    ⟨18503, [(257, 18503), (43, 257), (11, 43)], 0, 3⟩,
    ⟨18427, [(271, 18427), (17, 18427)], 0, 17⟩,
    ⟨18223, [(67, 18223), (17, 18223)], 0, 17⟩,
    ⟨17291, [(131, 17291), (11, 17291)], 0, 3⟩,
    ⟨17027, [(43, 17027), (11, 17027)], 0, 3⟩,
    ⟨14057, [(71, 14057), (11, 14057)], 0, 3⟩,
    ⟨13781, [(2297, 13781), (383, 2297)], 0, 3⟩,
    ⟨13751, [(191, 13751)], 0, 3⟩,
    ⟨13697, [(761, 13697), (127, 761)], 0, 3⟩,
    ⟨13487, [(281, 13487), (47, 281)], 0, 3⟩,
    ⟨13463, [(17, 13463), (11, 13463)], 0, 3⟩,
    ⟨13367, [(557, 13367), (31, 557)], 0, 3⟩,
    ⟨13163, [(1097, 13163), (61, 1097), (31, 61)], 0, 3⟩,
    ⟨13043, [(1087, 13043), (17, 1087)], 0, 3⟩,
    ⟨13007, [(271, 13007), (17, 271)], 0, 3⟩,
    ⟨12983, [(541, 12983), (271, 541), (17, 271)], 0, 3⟩,
    ⟨12953, [(127, 12953), (17, 12953)], 0, 3⟩,
    ⟨12671, [(11, 12671)], 0, 3⟩,
    ⟨12647, [(31, 12647), (17, 12647)], 0, 3⟩,
    ⟨12611, [(1051, 12611), (263, 1051), (11, 263)], 0, 3⟩,
    ⟨12451, [(283, 12451), (71, 283), (11, 12451)], 0, 3⟩,
    ⟨12377, [(2063, 12377), (43, 2063), (11, 43)], 0, 3⟩,
    ⟨12253, [(557, 12253), (31, 557), (11, 12253)], 0, 3⟩,
    ⟨12211, [(71, 12211), (43, 12211), (11, 43)], 0, 3⟩,
    ⟨11923, [(271, 11923), (17, 271), (11, 11923)], 0, 3⟩,
    ⟨11593, [(31, 11593), (17, 11593), (11, 11593)], 0, 3⟩,
    ⟨11527, [(131, 11527), (11, 11527)], 0, 11⟩,
    ⟨11351, [(43, 11351), (11, 11351)], 0, 11⟩,
    ⟨10223, [(71, 10223)], 0, 3⟩,
    ⟨10133, [(563, 10133), (47, 563)], 0, 3⟩,
    ⟨9791, [(17, 9791)], 0, 3⟩,
    ⟨9587, [(47, 9587), (17, 9587)], 0, 3⟩,
    ⟨9467, [(263, 9467), (11, 263)], 0, 3⟩,
    ⟨9431, [(131, 9431), (11, 131)], 0, 3⟩,
    ⟨9413, [(523, 9413), (131, 523), (11, 131)], 0, 3⟩,
    ⟨9371, [(71, 9371), (11, 9371)], 0, 3⟩,
    ⟨8941, [(263, 8941), (17, 8941), (11, 263)], 0, 3⟩,
    ⟨8737, [(257, 8737), (43, 257), (17, 8737), (11, 43)], 0, 3⟩,
    ⟨8513, [(43, 8513), (11, 8513)], 0, 3⟩,
    ⟨6833, [(67, 6833), (17, 6833)], 0, 3⟩,
    ⟨6791, [(283, 6791), (71, 283)], 0, 3⟩,
    ⟨6737, [(1123, 6737), (281, 1123), (47, 281)], 0, 3⟩,
    ⟨6673, [(71, 6673), (47, 6673)], 0, 3⟩,
    ⟨6581, [(1097, 6581), (61, 1097), (31, 61)], 0, 3⟩,
    ⟨6521, [(1087, 6521), (17, 1087)], 0, 3⟩,
    ⟨6491, [(541, 6491), (271, 541), (17, 271)], 0, 3⟩,
    ⟨6323, [(31, 6323), (17, 6323)], 0, 3⟩,
    ⟨6311, [(263, 6311), (11, 263)], 0, 3⟩,
    ⟨6287, [(131, 6287), (11, 131)], 0, 3⟩,
    ⟨6247, [(71, 6247), (11, 6247)], 0, 3⟩,
    ⟨6221, [(61, 6221), (31, 61), (17, 6221)], 0, 3⟩,
    ⟨6203, [(47, 6203), (11, 6203)], 0, 3⟩,
    ⟨6197, [(1033, 6197), (47, 1033), (11, 1033)], 0, 3⟩,
    ⟨5653, [(257, 5653), (43, 257), (11, 5653)], 0, 11⟩,
    ⟨4877, [(271, 4877), (17, 271)], 0, 3⟩,
    ⟨4793, [(47, 4793), (17, 4793)], 0, 3⟩,
    ⟨4733, [(263, 4733), (11, 263)], 0, 3⟩,
    ⟨4421, [(67, 4421), (17, 67), (11, 4421)], 0, 3⟩,
    ⟨3407, [(71, 3407)], 0, 3⟩,
    ⟨3371, [(281, 3371), (47, 281)], 0, 3⟩,
    ⟨3251, [(271, 3251), (17, 271)], 0, 3⟩,
    ⟨3167, [(11, 3167)], 0, 3⟩,
    ⟨3137, [(523, 3137), (131, 523), (11, 131)], 0, 3⟩,
    ⟨3083, [(257, 3083), (43, 257), (11, 43)], 0, 3⟩,
    ⟨2837, [(43, 2837), (11, 2837)], 0, 11⟩,
    ⟨2447, [(17, 2447)], 0, 3⟩,
    ⟨2411, [(67, 2411), (17, 67)], 0, 3⟩,
    ⟨2357, [(131, 2357), (11, 131)], 0, 3⟩,
    ⟨2243, [(17, 2243), (11, 2243)], 0, 3⟩,
    ⟨1697, [(283, 1697), (71, 283)], 0, 3⟩,
    ⟨1607, [(67, 1607), (17, 67)], 0, 3⟩,
    ⟨1597, [(47, 1597), (17, 1597)], 0, 3⟩,
    ⟨1583, [(11, 1583)], 0, 3⟩,
    ⟨1571, [(131, 1571), (11, 131)], 0, 3⟩,
    ⟨1277, [(71, 1277)], 0, 3⟩,
    ⟨1223, [(17, 1223)], 0, 3⟩,
    ⟨773, [(43, 773), (11, 43)], 0, 3⟩,
    ⟨401, [(67, 401), (17, 67)], 0, 3⟩,
    ⟨373, [(17, 373), (11, 373)], 0, 3⟩,
    ⟨197, [(11, 197)], 0, 3⟩,
    ⟨101, [(17, 101)], 0, 3⟩
  ]

private def support : ℕ := 6459265826215008304032551455050713727750737750053420564216315009519717025086016540322698405297204765466679227768886939079076671766626063921006351485220679901074359212783070012834707216041375811881066616251028216646977908016278987232695135124915640834065002814104915958339019491422863345396090831426048762747444379047843428420514187831600323842957413996506787485493048187220216544661539157902623203016442728689476006719932954468385308471051126364765559590326265531252286110843071805090215416355278065159651136614563305500013901440798963637215821941083477272017749558627479284404557237400906073095462818537827193435538395493450453162543457762329095890179238071992047428826135493955542018635883349449513595598254347785300550488500637739307614269605481405754007558095942320128

private def goodRoots : List ℕ := goodTrees.map Tree.root
private def allRoots : List ℕ := goodRoots ++ badTrees.map Tree.root

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem goodRoots_checked :
    goodRoots.all (fun p => decide (3 < p ∧ p ≤ 100000) && trial p 2 315) = true := by
  decide

private theorem goodRoot_prime {p : ℕ} (hp : p ∈ goodRoots) : p.Prime ∧ 3 < p := by
  have h := List.all_eq_true.mp goodRoots_checked p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(prime_screen h.1.2 (by have := h.1.1; omega)).mp h.2, h.1.1⟩

private def edgeCheck : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | seen, (p, q) :: es =>
      (goodRoots.contains p && seen.contains q && decide (p ∣ q + 1)) && edgeCheck (p :: seen) es

private theorem edgeCheck_sound {seen : List ℕ} {es : List (ℕ × ℕ)}
    (h : edgeCheck seen es = true) :
    (∀ (W : Finset ℕ), (∀ r ∈ W, ∀ p, p.Prime → 3 < p → p ∣ r + 1 → p ∈ W) →
      (∀ p ∈ seen, p ∈ W) → ∀ p ∈ es.map Prod.fst, p ∈ W) ∧
    (∀ p ∈ es.map Prod.fst, ∃ q ∈ seen ++ es.map Prod.fst, p ∣ q + 1) := by
  induction es generalizing seen with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨p, q⟩
    simp only [edgeCheck, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hq⟩, hd⟩, hc⟩ := h
    obtain ⟨hs, hparent⟩ := ih hc
    constructor
    · intro W cl hseen r hr
      obtain ⟨hprime, h3⟩ := goodRoot_prime hp
      have hpW := cl q (hseen q hq) p hprime h3 hd
      simp only [List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hpW
      · apply hs W cl ?_ r hr
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hpW
        · exact hseen s hs
    · intro r hr
      simp only [List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨q, List.mem_append_left _ hq, hd⟩
      · obtain ⟨s, hs, hd⟩ := hparent r hr
        exact ⟨s, by simpa [or_left_comm] using hs, hd⟩

private def baseCheck (t : Tree) : Bool :=
  edgeCheck [t.root] t.edges && decide t.nodes.Nodup

private def goodCheck (t : Tree) : Bool :=
  baseCheck t && decide (3 ^ t.weight ∣ t.den ∧ ¬ 3 ^ (t.weight + 1) ∣ t.den)

private def badCheck (t : Tree) : Bool :=
  baseCheck t &&
    if t.obstruction = 3 then decide (27 ∣ t.den)
    else goodRoots.contains t.obstruction && decide (t.obstruction ^ 2 ∣ t.den)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem good_checked : goodTrees.all goodCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bad_checked : badTrees.all badCheck = true := by decide +kernel

private theorem Tree.set_contains_root (t : Tree) : t.root ∈ t.set := by
  simp [Tree.set, Tree.nodes]

private theorem Tree.set_sub {t : Tree} (h : baseCheck t = true) {W : Finset ℕ}
    (cl : ∀ r ∈ W, ∀ p, p.Prime → 3 < p → p ∣ r + 1 → p ∈ W)
    (hr : t.root ∈ W) : t.set ⊆ W := by
  have facts := (edgeCheck_sound (Bool.and_eq_true_iff.mp h).1).1
  intro p hp
  simp only [Tree.set, Tree.nodes, List.mem_toFinset, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hr
  · exact facts W cl (by simpa) p hp

private theorem Tree.parent {t : Tree} (h : baseCheck t = true) {p : ℕ}
    (hp : p ∈ t.set) (hn : p ≠ t.root) : ∃ q ∈ t.set, p ∣ q + 1 := by
  have facts := (edgeCheck_sound (Bool.and_eq_true_iff.mp h).1).2
  simp only [Tree.set, Tree.nodes, List.mem_toFinset, List.mem_cons, hn, false_or] at hp
  obtain ⟨q, hq, hd⟩ := facts p hp
  exact ⟨q, by simpa [Tree.set, Tree.nodes] using hq, hd⟩

private theorem Tree.products {t : Tree} (h : baseCheck t = true) :
    numerator t.set = t.num ∧ denominator t.set = t.den := by
  have nd : t.nodes.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact ⟨by simpa [numerator, Tree.set, Tree.num] using (List.prod_toFinset id nd),
    by simpa [denominator, Tree.set, Tree.den] using (List.prod_toFinset (· + 1) nd)⟩

private theorem Tree.weight_eq {t : Tree} (h : goodCheck t = true) : ternary t.set = t.weight := by
  obtain ⟨hb, hw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd, hn⟩ : 3 ^ t.weight ∣ t.den ∧ ¬ 3 ^ (t.weight + 1) ∣ t.den := of_decide_eq_true hw
  rw [← (Tree.products (t := t) hb).2] at hd hn
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (denominator_pos t.set).ne', denominator_fac] at hd hn
  unfold ternary
  omega

private theorem Tree.excluded {t : Tree} (h : badCheck t = true) {W : Finset ℕ}
    (ledger : Ledger W) (h3 : ternary W ≤ 2) (hr : t.root ∈ W) : False := by
  obtain ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h
  have sub := Tree.set_sub (t := t) hb (fun _ hr p hp h3 hd => closed_of_ledger ledger hr hp h3 hd) hr
  have product := (Tree.products (t := t) hb).2
  by_cases h : t.obstruction = 3
  · simp only [if_pos h] at hd
    have h27 : (3 : ℕ) ^ 3 ∣ denominator t.set := by rw [product]; exact of_decide_eq_true hd
    rw [Nat.prime_three.pow_dvd_iff_le_factorization (denominator_pos t.set).ne', denominator_fac] at h27
    have hs := sub_sum sub 3
    unfold ternary at h3
    omega
  · simp only [if_neg h, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hd
    obtain ⟨hp, hp3⟩ := goodRoot_prime hd.1
    have hsq := hd.2
    rw [← product, hp.pow_dvd_iff_le_factorization (denominator_pos t.set).ne', denominator_fac] at hsq
    have hs := sub_sum sub t.obstruction
    have hl := ledger t.obstruction hp hp3
    split at hl <;> omega

private def candidate (r : ℕ) : Bool :=
  if r ≤ 7 ∨ r = 23 ∨ r = 137 ∨ r = 547 then true
  else if support % (r + 1) = 0 && trial r 2 315 then allRoots.contains r
  else true

private def block (b : ℕ) : Bool := (List.range' (1000 * b) 1000).all (fun i => candidate (2 * i + 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocks_checked (b : ℕ) (hb : b < 50) : block b = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem support_eq : support = 2 ^ 17 * 3 ^ 2 * numerator goodRoots.toFinset := by
  have hn : goodRoots.Nodup := by decide +kernel
  rw [numerator, List.prod_toFinset _ hn]
  decide

private theorem in_good_inventory {W : Finset ℕ} (pr : primesInRange W) (ledger : Ledger W)
    (h3 : ternary W ≤ 2) : ∀ r ∈ W, r ∈ goodRoots := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    obtain ⟨hp, h7, hB, hx⟩ := pr r hr
    have exclude : ¬ (r ≤ 7 ∨ r = 23 ∨ r = 137 ∨ r = 547) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    have hdiv : r + 1 ∣ support := by
      rw [support_eq]
      refine div_inventory pr ledger h3 ?_ hr ?_
      · intro p hp
        have := (goodRoot_prime (List.mem_toFinset.mp hp)).2
        omega
      · intro p hp hlt
        exact List.mem_toFinset.mpr (ih p hlt hp)
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
    have hn : i / 1000 < 50 := by omega
    have hm : i ∈ List.range' (1000 * (i / 1000)) 1000 := by
      rw [List.mem_range']
      obtain ⟨k, hk, h⟩ : ∃ k, k < 1000 ∧ i = 1000 * (i / 1000) + k := ⟨i % 1000, by omega, by omega⟩
      exact ⟨k, hk, by simpa only [one_mul] using h⟩
    have h := List.all_eq_true.mp (blocks_checked _ hn) i hm
    have eq : r = 2 * i + 1 := by omega
    rw [← eq] at h
    have hs : trial r 2 315 = true := (prime_screen hB (by omega)).mpr hp
    simp only [candidate, if_neg exclude, Nat.dvd_iff_mod_eq_zero.mp hdiv, hs, decide_true,
      Bool.true_and, if_true, List.contains_iff_mem] at h
    rcases List.mem_append.mp h with h | h
    · exact h
    · obtain ⟨t, ht, heq⟩ := List.mem_map.mp h
      exact (Tree.excluded (t := t) (List.all_eq_true.mp bad_checked t ht) ledger h3 (heq ▸ hr)).elim

private def Closed (R : Finset ℕ) : Prop :=
  ∀ r ∈ R, ∀ p, p.Prime → 3 < p → p ∣ r + 1 → p ∈ R

private theorem closed_remove {W R : Finset ℕ} {t : Tree}
    (pr : primesInRange W) (ledger : Ledger W) (sub : R ⊆ W) (cl : Closed R)
    (hT : t.set ⊆ R) (hb : baseCheck t = true) (largest : ∀ r ∈ R, r ≤ t.root) :
    Closed (R \ t.set) := by
  intro i hi p hp hp3 hd
  obtain ⟨hiR, hiT⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_sdiff.mpr ⟨cl i hiR p hp hp3 hd, ?_⟩
  intro hpT
  by_cases eq : p = t.root
  · have pi := pr i (sub hiR)
    have hlt := factor_lt hp pi.1 hp3 pi.2.1 hd
    have h := largest i hiR
    omega
  · obtain ⟨j, hj, hdj⟩ := Tree.parent (t := t) hb hpT eq
    have hEq := unique_parent ledger (sub hiR) (sub (hT hj)) hp hp3 hd hdj
    exact hiT (hEq ▸ hj)

private def Lower (n d : ℕ) : Prop := 1000000 * d ≤ 1125001 * n
private def Enough (n d : ℕ) : Prop := 625 * d ≤ 703 * n

private theorem lower_of_subset {A W : Finset ℕ} (sub : A ⊆ W)
    (h : Lower (numerator W) (denominator W)) : Lower (numerator A) (denominator A) := by
  have sumN : numerator (W \ A) * numerator A = numerator W := Finset.prod_sdiff sub
  have sumD : denominator (W \ A) * denominator A = denominator W := Finset.prod_sdiff sub
  have mono : numerator (W \ A) ≤ denominator (W \ A) := by
    unfold numerator denominator
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have dh := denominator_pos (W \ A)
  unfold Lower at h ⊢
  apply Nat.le_of_mul_le_mul_left (c := denominator (W \ A)) ?_ dh
  calc
    _ = 1000000 * denominator W := by rw [← sumD]; ac_rfl
    _ ≤ 1125001 * numerator W := h
    _ = (1125001 * numerator A) * numerator (W \ A) := by rw [← sumN]; ac_rfl
    _ ≤ (1125001 * numerator A) * denominator (W \ A) := Nat.mul_le_mul_left _ mono
    _ = _ := Nat.mul_comm ..

private structure State where
  seen : List ℕ
  weight : ℕ
  num : ℕ
  den : ℕ

private def State.set (s : State) : Finset ℕ := s.seen.toFinset

private def initial : State := ⟨[], 0, 1, 1⟩

private def State.add (s : State) (t : Tree) : State :=
  ⟨t.nodes ++ s.seen, s.weight + t.weight, s.num * t.num, s.den * t.den⟩

private def State.matches (s : State) : Prop :=
  s.weight = ternary s.set ∧ s.num = numerator s.set ∧ s.den = denominator s.set

private theorem State.add_set (s : State) (t : Tree) : (s.add t).set = s.set ∪ t.set := by
  simp [State.set, State.add, Tree.set, List.toFinset_append, Finset.union_comm]

private theorem State.add_matches {s : State} {t : Tree} (hs : s.matches)
    (ht : goodCheck t = true) (dis : Disjoint s.set t.set) : (s.add t).matches := by
  have hprod := Tree.products (t := t) (Bool.and_eq_true_iff.mp ht).1
  unfold State.matches
  rw [State.add_set]
  simp only [State.add, hs.1, hs.2.1, hs.2.2, ← hprod.1, ← hprod.2, ← Tree.weight_eq (t := t) ht,
    ternary, numerator, denominator, Finset.sum_union dis, Finset.prod_union dis, and_self]

private def canAdd (limit : ℕ) (s : State) (t : Tree) : Bool :=
  decide (s.weight + t.weight ≤ limit) &&
    !(t.nodes.any (fun p => s.seen.contains p)) &&
    decide (1000000 * (s.den * t.den) ≤ 1125001 * (s.num * t.num))

private theorem canAdd_sound {limit : ℕ} {s : State} {t : Tree} {W : Finset ℕ}
    (hs : s.matches) (ht : goodCheck t = true) (dis : Disjoint s.set t.set)
    (sub : s.set ∪ t.set ⊆ W) (hBudget : ternary W ≤ limit)
    (hLow : Lower (numerator W) (denominator W)) : canAdd limit s t = true := by
  have hmatch := State.add_matches hs ht dis
  have hsub : (s.add t).set ⊆ W := by rw [State.add_set]; exact sub
  have hbudget' : (s.add t).weight ≤ limit := by
    rw [hmatch.1]
    exact (sub_sum hsub 3).trans hBudget
  have hlow' : Lower (s.add t).num (s.add t).den := by
    rw [hmatch.2.1, hmatch.2.2]
    exact lower_of_subset hsub hLow
  have hdis : (t.nodes.any (fun p => s.seen.contains p)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    exact (Finset.disjoint_left.mp dis (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)))
      (List.mem_toFinset.mpr hp)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hbudget', by rw [hdis]; rfl⟩,
    decide_eq_true hlow'⟩

private def search (limit : ℕ) (s : State) : List Tree → Bool
  | [] => decide (625 * s.den ≤ 703 * s.num)
  | t :: ts =>
    search limit s ts && (if canAdd limit s t then search limit (s.add t) ts else true)

private theorem search_sound {W : Finset ℕ} (pr : primesInRange W) (ledger : Ledger W)
    {limit : ℕ} (hBudget : ternary W ≤ limit) (hLow : Lower (numerator W) (denominator W))
    (ts : List Tree) (s : State) (hts : ∀ t ∈ ts, t ∈ goodTrees)
    (ord : ts.Pairwise (fun a b => b.root < a.root)) (hs : s.matches) (sub : s.set ⊆ W)
    (cl : Closed (W \ s.set)) (cover : ∀ r ∈ W \ s.set, ∃ t ∈ ts, t.root = r)
    (ok : search limit s ts = true) : Enough (numerator W) (denominator W) := by
  induction ts generalizing s with
  | nil =>
    have eq : s.set = W := by
      apply Finset.Subset.antisymm sub
      intro r hr
      by_contra hn
      obtain ⟨t, ht, _⟩ := cover r (Finset.mem_sdiff.mpr ⟨hr, hn⟩)
      exact List.not_mem_nil ht
    unfold Enough
    rw [← eq, ← hs.2.1, ← hs.2.2]
    exact of_decide_eq_true ok
  | cons t ts ih =>
    have htail : ∀ u ∈ ts, u ∈ goodTrees := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    obtain ⟨lt_head, ord_tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨skip, enter⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hr : t.root ∈ W \ s.set
    · have tc := List.all_eq_true.mp good_checked t (hts t List.mem_cons_self)
      have bc := (Bool.and_eq_true_iff.mp tc).1
      have subT := Tree.set_sub (t := t) bc cl hr
      have maxT : ∀ r ∈ W \ s.set, r ≤ t.root := by
        intro r hR
        obtain ⟨u, hu, rfl⟩ := cover r hR
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le_rfl
        · exact (lt_head _ hu).le
      have dis : Disjoint s.set t.set := Finset.disjoint_left.mpr fun p hp hq =>
        (Finset.mem_sdiff.mp (subT hq)).2 hp
      have sub' : s.set ∪ t.set ⊆ W := Finset.union_subset sub
        (subT.trans Finset.sdiff_subset)
      have allow := canAdd_sound hs tc dis sub' hBudget hLow
      simp only [allow, if_true] at enter
      have cl' := closed_remove pr ledger Finset.sdiff_subset cl subT bc maxT
      have eq : W \ (s.add t).set = (W \ s.set) \ t.set := by
        rw [State.add_set, Finset.sdiff_union_distrib, Finset.sdiff_sdiff_left']
      refine ih (s.add t) htail ord_tail (State.add_matches hs tc dis) ?_ ?_ ?_ enter
      · simpa only [State.add_set] using sub'
      · simpa only [eq] using cl'
      · rw [eq]
        intro r hR
        obtain ⟨hR, hn⟩ := Finset.mem_sdiff.mp hR
        obtain ⟨u, hu, heq⟩ := cover r hR
        rcases List.mem_cons.mp hu with rfl | hu
        · exact (hn (heq ▸ Tree.set_contains_root u)).elim
        · exact ⟨u, hu, heq⟩
    · refine ih s htail ord_tail hs sub cl ?_ skip
      intro r hR
      obtain ⟨u, hu, heq⟩ := cover r hR
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hr (heq.symm ▸ hR)).elim
      · exact ⟨u, hu, heq⟩

private def verifyStart (limit i : ℕ) : Bool :=
  match goodTrees.drop i with
  | [] => true
  | t :: ts => if canAdd limit initial t then search limit (initial.add t) ts else true

private def searchBlock (limit b : ℕ) : Bool :=
  (List.range' (4 * b) 4).all (verifyStart limit)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tree_count : goodTrees.length = 192 := by decide +kernel

private theorem search_of_blocks (limit : ℕ)
    (ok : ∀ b, b < 48 → searchBlock limit b = true) : search limit initial goodTrees = true := by
  suffices h : ∀ n ≤ goodTrees.length, search limit initial (goodTrees.drop (goodTrees.length - n)) = true by
    simpa only [Nat.sub_self, List.drop_zero] using h goodTrees.length le_rfl
  intro n
  induction n with
  | zero => simp [search, initial]
  | succ n ih =>
    intro hn
    let i := goodTrees.length - (n + 1)
    have hi : i < goodTrees.length := by dsimp [i]; omega
    have hieq : i + 1 = goodTrees.length - n := by dsimp [i]; omega
    have htail := ih (show n ≤ goodTrees.length by omega)
    rw [← hieq] at htail
    have hb : i / 4 < 48 := by rw [tree_count] at hi; omega
    have hm : i ∈ List.range' (4 * (i / 4)) 4 := by rw [List.mem_range'_1]; omega
    have hbranch := List.all_eq_true.mp (ok _ hb) i hm
    change search limit initial (goodTrees.drop i) = true
    rw [List.drop_eq_getElem_cons hi]
    unfold verifyStart at hbranch
    rw [List.drop_eq_getElem_cons hi] at hbranch
    exact Bool.and_eq_true_iff.mpr ⟨htail, hbranch⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trees_descending : goodTrees.Pairwise (fun a b => b.root < a.root) := by
  decide +kernel

private theorem prefix_gap {limit : ℕ} (limit_le_two : limit ≤ 2)
    (ok : search limit initial goodTrees = true) (W : Finset ℕ)
    (pr : primesInRange W) (ledger : Ledger W) (budget : ternary W ≤ limit)
    (low : (1000000 : ℚ) / 1125001 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) :
    (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
  have ratio : (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) =
      (numerator W : ℚ) / (denominator W : ℚ) := by
    simp [Finset.prod_div_distrib, numerator, denominator, Nat.cast_prod]
  have dpos : (0 : ℚ) < (denominator W : ℚ) := by exact_mod_cast denominator_pos W
  rw [ratio, div_le_div_iff₀ (by norm_num) dpos] at low ⊢
  have hlow : Lower (numerator W) (denominator W) := by
    unfold Lower
    rw [Nat.mul_comm 1125001]
    exact_mod_cast low
  have hs : initial.matches := by simp [initial, State.matches, State.set, ternary, numerator, denominator]
  have hs0 : initial.set = ∅ := rfl
  have hcl : Closed (W \ initial.set) := by
    rw [hs0, Finset.sdiff_empty]
    exact fun _ hr _ hp h3 hd => closed_of_ledger ledger hr hp h3 hd
  have cover : ∀ r ∈ W \ initial.set, ∃ t ∈ goodTrees, t.root = r := by
    intro r hr
    exact List.mem_map.mp (in_good_inventory pr ledger (budget.trans limit_le_two) r (Finset.mem_sdiff.mp hr).1)
  have enough := search_sound pr ledger budget hlow goodTrees initial (fun _ h => h)
    trees_descending hs (hs0 ▸ Finset.empty_subset W) hcl cover ok
  unfold Enough at enough
  rw [mul_comm _ (703 : ℚ)]
  exact_mod_cast enough

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem forest_checked (b : ℕ) (hb : b < 48) : searchBlock 1 b = true := by
  interval_cases b <;> decide +kernel

end PrefixCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro W pr ledger budget low
  exact PrefixCertificate.prefix_gap (limit := 1) (by decide)
    (PrefixCertificate.search_of_blocks 1 PrefixCertificate.forest_checked) W pr ledger budget low

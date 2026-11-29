import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1
import Mathlib

/-!
# An Oppermann interval check up to 2500

For each x, search for a number coprime to the product of the small primes.
The kernel verifies the divisor test and checks each interval.
-/

namespace OMA.Oppermann1001To2500

private def smallPrimeProduct : ℕ :=
  7947796959600957702254862590703262317927824266262268612936395292533468766937017819269761787001554512094319330271761601621982822032279923629214580687104937613891355221964308065384715003733485767094408899660567910354378027852618672783912515042934115929598686696170785929860765172083423724317175919636895063846837689673347110139582101045906776752747713548888502637245278413236430803371939940944327500818539816966654608267773159311187380087419015738305436302023786598009719079254664035084898840569872138783363480874999098434419261979924138853793806772641876481686752611951606754623645192043606093612119866023100607121142421109996232705633558717209105804351125055876484295316416518651176796031957891656107576538096150126846040239117172235372515100358541946001063495018856487863347484450496713105861209334503481928981019296299312545913499683786460445436139059956771146553551112906298285358165029084018874067621716867111742336410370499909591635708002240346482779910294692571274141341088992904881261524386937824844664624867353709567182693015069127274152084293946370

/-- Check the predicate on `count` consecutive numbers starting at `start`. -/
private def checkRange (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, start => test start && checkRange test count (start + 1)

private theorem checkRange_sound (test : ℕ → Bool) (count start : ℕ)
    (h : checkRange test count start = true) {x : ℕ} (hlo : start ≤ x)
    (hhi : x < start + count) : test x = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (start + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
private theorem smallDivisorTest :
    checkRange (fun d => Nat.gcd d smallPrimeProduct != 1) 2499 2 = true := by
  decide +kernel

private theorem prime_of_small_coprime {n : ℕ} (hlo : 2 ≤ n) (hhi : n < 2501 ^ 2)
    (hg : Nat.gcd n smallPrimeProduct = 1) : n.Prime := by
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hmin := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hle : n.minFac ≤ 2500 := by nlinarith
  have htest := checkRange_sound _ _ _ smallDivisorTest hmin (by omega)
  have hnot : Nat.gcd n.minFac smallPrimeProduct ≠ 1 := by simpa using htest
  exact hnot (Nat.eq_one_of_dvd_one (hg ▸
    Nat.gcd_dvd_gcd_of_dvd_left smallPrimeProduct (Nat.minFac_dvd n)))

private def search (upper : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, candidate =>
    (decide (candidate < upper) && (Nat.gcd candidate smallPrimeProduct == 1)) ||
      search upper fuel (candidate + 1)

private theorem search_sound (upper fuel candidate : ℕ) (hlo : 2 ≤ candidate)
    (hhi : upper ≤ 2501 ^ 2) (h : search upper fuel candidate = true) :
    ∃ p, candidate ≤ p ∧ p < upper ∧ Nat.Prime p := by
  induction fuel generalizing candidate with
  | zero => simp [search] at h
  | succ fuel ih =>
    simp only [search, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hg⟩ | h
    · exact ⟨candidate, le_rfl, hlt, prime_of_small_coprime hlo (hlt.trans_le hhi) hg⟩
    · obtain ⟨p, hp, hlt, hpr⟩ := ih (candidate + 1) (by omega) h
      exact ⟨p, by omega, hlt, hpr⟩

private def intervalTest (x : ℕ) : Bool := search (x * (x + 1)) 256 (x ^ 2 + 1)

set_option maxRecDepth 16000 in
private theorem intervalTests : checkRange intervalTest 1500 1001 = true := by
  decide +kernel

theorem between (x : ℕ) (hlo : 1000 < x) (hhi : x ≤ 2500) :
    ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime := by
  have ht := checkRange_sound _ _ _ intervalTests (show 1001 ≤ x by omega) (by omega)
  have hupper := Nat.mul_le_mul hhi (Nat.add_le_add_right hhi 1)
  obtain ⟨p, hp, hlt, hpr⟩ := search_sound (x * (x + 1)) 256 (x ^ 2 + 1)
    (by nlinarith) (hupper.trans (by decide)) ht
  exact ⟨p, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hpr⟩

end OMA.Oppermann1001To2500

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1.H1 :=
  fun x hlo _ hhi => OMA.Oppermann1001To2500.between x hlo hhi

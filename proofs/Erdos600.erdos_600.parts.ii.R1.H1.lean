import OMAReductions.R_Erdos600_erdos_600_parts_ii_R1
import Mathlib

/-! A triangle on an edge is determined by its third vertex. Disjoint triangles
give an unbounded lower bound for the thresholds, so integer rounding in the
multiplicative comparison does not affect the limit. -/

namespace OMA.Erdos600Ratio

open Finset SimpleGraph Erdos600 Filter
open scoped Classical Topology

private noncomputable def common {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) :
    Finset V := univ.filter fun w => G.Adj u w ∧ G.Adj v w

private theorem triangle_count {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) : (G.trianglesContaining s(u, v)).card = (common G u v).card := by
  classical
  symm
  apply Finset.card_bij (fun w _ => insert w ({u, v} : Finset V))
  · intro w hw
    have h := (mem_filter.mp hw).2
    apply mem_filter.mpr
    refine ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨h.1.symm, h.2.symm, huv⟩), ?_⟩
    simp [Sym2.toFinset_mk_eq]
  · intro w hw x hx hEq
    have h := (mem_filter.mp hw).2
    have hmem : w ∈ insert x ({u, v} : Finset V) := hEq ▸ mem_insert_self w _
    simpa [h.1.ne.symm, h.2.ne.symm] using hmem
  · intro t ht
    have ⟨htc, hpair⟩ := mem_filter.mp ht
    have hpair' : ({u, v} : Finset V) ⊆ t := by simpa [Sym2.toFinset_mk_eq] using hpair
    have hun : ¬ t ⊆ ({u, v} : Finset V) := by
      intro h
      have hle := card_le_card h
      rw [(mem_cliqueFinset_iff.mp htc).card_eq] at hle
      simp [huv.ne] at hle
    obtain ⟨w, hwt, hwp⟩ := not_subset.mp hun
    have hwu : w ≠ u := fun he => hwp (by simp [he])
    have hwv : w ≠ v := fun he => hwp (by simp [he])
    have hcl := (mem_cliqueFinset_iff.mp htc).isClique
    have hu : u ∈ t := hpair' (by simp)
    have hv : v ∈ t := hpair' (by simp)
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, hcl hu hwt hwu.symm, hcl hv hwt hwv.symm⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · exact insert_subset hwt hpair'
    · rw [(mem_cliqueFinset_iff.mp htc).card_eq]
      simp [card_insert_of_notMem hwp, huv.ne]

private theorem property_iff (n e r : ℕ) : Erdos600Prop n e r ↔
    ∀ G : SimpleGraph (Fin n), e ≤ G.edgeFinset.card →
      (∀ u v, G.Adj u v → 1 ≤ (common G u v).card) →
      ∃ u v, G.Adj u v ∧ r ≤ (common G u v).card := by
  classical
  constructor
  · intro h G hG ht
    have hall : ∀ uv ∈ G.edgeFinset, (G.trianglesContaining uv).Nonempty := by
      intro uv
      induction uv using Sym2.ind with
      | h u v =>
        intro huv
        have adj : G.Adj u v := by simpa using huv
        exact card_pos.mp (by rw [triangle_count G adj]; exact ht u v adj)
    obtain ⟨uv, huv, hcount⟩ := h G hG hall
    induction uv using Sym2.ind with
    | h u v =>
      have adj : G.Adj u v := by simpa using huv
      exact ⟨u, v, adj, (triangle_count G adj) ▸ hcount⟩
  · intro h G hG ht
    have hall : ∀ u v, G.Adj u v → 1 ≤ (common G u v).card := by
      intro u v huv
      rw [← triangle_count G huv]
      exact card_pos.mpr (ht s(u,v) (by simpa using huv))
    obtain ⟨u, v, huv, hcount⟩ := h G hG hall
    exact ⟨s(u,v), by simpa using huv, (triangle_count G huv).symm ▸ hcount⟩

private theorem threshold_spec (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  classical
  change sInf {e : ℕ | Erdos600Prop n e r} ∈ {e : ℕ | Erdos600Prop n e r}
  apply Nat.sInf_mem
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, ?_⟩
  intro G hg _
  have hle : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  omega

private theorem threshold_mono (n r : ℕ) : eFunction n r ≤ eFunction n (r + 1) := by
  apply Nat.sInf_le
  intro G hg ht
  obtain ⟨uv, huv, hr⟩ := threshold_spec n (r + 1) G hg ht
  exact ⟨uv, huv, by omega⟩

private theorem threshold_lower {n k r : ℕ} (hr : 2 ≤ r) (hn : 3 * k ≤ n) :
    k < eFunction n r := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ u.val / 3 = v.val / 3 ∧ u.val / 3 < k
      symm := ⟨by
        intro u v h
        exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have one_common (u v : Fin n) (huv : G.Adj u v) : (common G u v).card = 1 := by
    obtain ⟨hne, hdiv, hk⟩ := huv
    have huvval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    let w : Fin n := ⟨3 * (u.val / 3) + (3 - u.val % 3 - v.val % 3), by omega⟩
    have hset : common G u v = {w} := by
      ext x
      simp only [common, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨hux, hdu, _⟩, ⟨hvx, hdv, _⟩⟩
        have huval : u.val ≠ x.val := fun h => hux (Fin.ext h)
        have hvval : v.val ≠ x.val := fun h => hvx (Fin.ext h)
        apply Fin.ext
        dsimp [w]
        omega
      · rintro rfl
        have hw0 : u.val ≠ w.val := by dsimp [w]; omega
        have hw1 : v.val ≠ w.val := by dsimp [w]; omega
        have hwd : u.val / 3 = w.val / 3 := by dsimp [w]; omega
        exact ⟨⟨fun h => hw0 (congrArg Fin.val h), hwd, hk⟩,
          ⟨fun h => hw1 (congrArg Fin.val h), hdiv.symm.trans hwd, hdiv ▸ hk⟩⟩
    simp [hset]
  let base (i : Fin k) : Fin n := ⟨3 * i.val, by omega⟩
  let next (i : Fin k) : Fin n := ⟨3 * i.val + 1, by omega⟩
  have joined (i : Fin k) : G.Adj (base i) (next i) := by
    have hne : base i ≠ next i := by
      intro eq
      have he := congrArg Fin.val eq
      dsimp [base, next] at he
      omega
    exact ⟨hne, by dsimp [base, next]; omega, by dsimp [base]; omega⟩
  let embed (i : Fin k) : G.edgeFinset := ⟨s(base i, next i), by simpa using joined i⟩
  have embed_inj : Function.Injective embed := by
    intro i j h
    have he : s(base i, next i) = s(base j, next j) := congrArg Subtype.val h
    rcases (Sym2.mk_eq_mk_iff (p := (base i, next i)) (q := (base j, next j))).mp he with he | he
    · apply Fin.ext
      have hval := congrArg (fun p : Fin n × Fin n => p.1.val) he
      dsimp [base] at hval
      omega
    · have hval := congrArg (fun p : Fin n × Fin n => p.1.val) he
      dsimp [base, next] at hval
      omega
  have hedges : k ≤ G.edgeFinset.card := by
    rw [← Fintype.card_coe G.edgeFinset, ← Fintype.card_fin k]
    exact Fintype.card_le_of_injective embed embed_inj
  by_contra! hc
  obtain ⟨u, v, huv, hcount⟩ := (property_iff _ _ _).mp (threshold_spec n r) G
    (hc.trans hedges) (fun u v huv => by simp [one_common u v huv])
  rw [one_common u v huv] at hcount
  omega

end OMA.Erdos600Ratio

open OMA.Erdos600Ratio Erdos600 in
theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_ii_R1.H1 := by
  classical
  intro comparison r hr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  let m := j + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsmall : (1 : ℝ) / m < ε / 2 := by simpa [m] using hj
  obtain ⟨N, hN⟩ := comparison r m hr hm
  refine ⟨max N (3 * m), ?_⟩
  intro n hn
  let a := eFunction n r
  let b := eFunction n (r + 1)
  have ha : m < a := threshold_lower hr ((le_max_right _ _).trans hn)
  have haR : 0 < (a : ℝ) := by exact_mod_cast (hm.trans ha)
  let E := a + a / m + 1
  have hprod : m * E = m * a + m * (a / m) + m := by simp [E, Nat.mul_add]
  have hd := Nat.mod_add_div a m
  have hmod := Nat.mod_lt a hm
  have hcomp : (m + 1) * a ≤ m * E := by rw [hprod, Nat.add_mul, one_mul]; omega
  have hb : b ≤ E := by
    apply Nat.sInf_le
    apply (property_iff n E (r + 1)).mpr
    intro G hg htri
    exact hN n ((le_max_left _ _).trans hn) a
      ((property_iff _ _ _).mp (threshold_spec n r)) G
      (hcomp.trans (Nat.mul_le_mul_left _ hg)) htri
  have hmul : (m : ℝ) * b ≤ ((m : ℝ) + 1) * a + m := by
    have hnat : m * b ≤ (m + 1) * a + m := by
      calc
        m * b ≤ m * E := Nat.mul_le_mul_left m hb
        _ = m * a + m * (a / m) + m := hprod
        _ ≤ m * a + a + m := Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_div_le a m) _) _
        _ = (m + 1) * a + m := by ring
    exact_mod_cast hnat
  have hlo : 1 ≤ (b : ℝ) / a := (le_div_iff₀ haR).mpr (by
    simpa using (show (a : ℝ) ≤ b by exact_mod_cast threshold_mono n r))
  have hhi : (b : ℝ) / a ≤ 1 + 1 / m + 1 / a := by
    calc
      (b : ℝ) / a = ((m : ℝ) * b) / ((m : ℝ) * a) := by field_simp
      _ ≤ (((m : ℝ) + 1) * a + m) / ((m : ℝ) * a) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = 1 + 1 / m + 1 / a := by field_simp
  have hrecip : (1 : ℝ) / a ≤ 1 / m :=
    one_div_le_one_div_of_le hmR (by exact_mod_cast ha.le)
  change dist ((b : ℝ) / a) 1 < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

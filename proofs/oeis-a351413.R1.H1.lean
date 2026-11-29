import OMAReductions.R_oeis_a351413_R1

/-! The XOR preference matrix gives an exact finite count of stable matchings. -/

namespace OMA.XorMatching

private abbrev Person := Fin 8
private abbrev Match := Person × Person

private def menRank (m w : Person) : Person := Fin.ofNat 8 (m.val ^^^ w.val)
private def womenRank (w m : Person) : Person := Fin.ofNat 8 (7 - (menRank m w).val)

private theorem men_inverse : ∀ m w : Person, menRank m (menRank m w) = w := by decide +kernel
private theorem women_inverse : ∀ w m : Person, womenRank w (womenRank w m) = m := by
  decide +kernel

private def instance8 : (Person → Equiv.Perm Person) × (Person → Equiv.Perm Person) :=
  (fun m => ⟨menRank m, menRank m, men_inverse m, men_inverse m⟩,
   fun w => ⟨womenRank w, womenRank w, women_inverse w, women_inverse w⟩)

private def Blocks (a b : Match) : Prop :=
  menRank a.1 b.2 < menRank a.1 a.2 ∧ womenRank b.2 a.1 < womenRank b.2 b.1

private def Compatible (a b : Match) : Prop :=
  a.2 ≠ b.2 ∧ ¬ Blocks a b ∧ ¬ Blocks b a

private instance (a b : Match) : Decidable (Compatible a b) := by
  unfold Compatible Blocks
  infer_instance

private theorem Compatible.flip {a b : Match} (h : Compatible a b) : Compatible b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

/-- Extend a prefix only when the new pair uses a fresh partner and creates no blocking pair. -/
private def extend (prior : List Match) : List Person → List (List Match)
  | [] => [[]]
  | m :: rest => (List.finRange 8).flatMap fun w =>
    if prior.all (fun q => decide (Compatible (m,w) q)) then
      (extend ((m,w) :: prior) rest).map ((m,w) :: ·)
    else []

private theorem mem_extend {prior : List Match} {men : List Person} {pairs : List Match} :
    pairs ∈ extend prior men ↔
      pairs.map Prod.fst = men ∧ pairs.Pairwise (fun p q => Compatible q p) ∧
      ∀ p ∈ pairs, ∀ q ∈ prior, Compatible p q := by
  induction men generalizing prior pairs with
  | nil => cases pairs <;> simp [extend]
  | cons m rest ih =>
    simp only [extend, List.mem_flatMap]
    constructor
    · rintro ⟨w, _, h⟩
      split at h
      · rename_i ht
        obtain ⟨tail, htmem, rfl⟩ := List.mem_map.mp h
        obtain ⟨heq, hpair, hprev⟩ := ih.mp htmem
        refine ⟨by simp [heq], List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
        · exact fun p hp => hprev p hp _ (by simp)
        · intro p hp q hq
          rcases List.mem_cons.mp hp with rfl | hp
          · exact of_decide_eq_true (List.all_eq_true.mp ht q hq)
          · exact hprev p hp q (by simp [hq])
      · simp at h
    · rintro ⟨hfst, hpair, hprev⟩
      cases pairs with
      | nil => simp at hfst
      | cons head tail =>
        obtain ⟨hm, ht⟩ := List.cons.inj hfst
        obtain ⟨m', w⟩ := head
        change m' = m at hm
        subst m'
        have hok : prior.all (fun q => decide (Compatible (m,w) q)) = true := by
          apply List.all_eq_true.mpr
          exact fun q hq => decide_eq_true (hprev _ (by simp) q hq)
        refine ⟨w, by simp, ?_⟩
        rw [if_pos hok]
        refine List.mem_map.mpr ⟨tail, ih.mpr ⟨ht, (List.pairwise_cons.mp hpair).2, ?_⟩, rfl⟩
        intro p hp q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (List.pairwise_cons.mp hpair).1 p hp
        · exact hprev p (by simp [hp]) q hq

private def stableLists := extend [] (List.finRange 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def sizeCertificate : PLift (stableLists.length = 268) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def noDupCertificate : PLift stableLists.Nodup := ⟨by decide +kernel⟩


private def indexed (f : Person → Person) : List Match := List.ofFn (fun i => (i, f i))

private theorem indexed_injective : Function.Injective indexed := by
  intro f g h
  funext i
  exact congrArg Prod.snd (congrFun (List.ofFn_inj.mp h) i)

private theorem map_fst_indexed (f : Person → Person) :
    (indexed f).map Prod.fst = List.finRange 8 := by
  simp [indexed, List.finRange]

private theorem list_is_indexed {l : List Match} (h : l.map Prod.fst = List.finRange 8) :
    ∃ f : Person → Person, indexed f = l := by
  have hlen : l.length = 8 := by simpa using congrArg List.length h
  let f (i : Person) : Person := (l[i.val]'(by rw [hlen]; exact i.isLt)).2
  refine ⟨f, List.ext_getElem (by simp [indexed, hlen]) ?_⟩
  intro i hi hj
  have hf : i < (List.finRange 8).length := by simpa [hlen] using hj
  have hm : i < (l.map Prod.fst).length := by simpa using hj
  have hl := congrArg (fun xs : List Person => xs[i]?) h
  rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hf, List.getElem_map,
    List.getElem_finRange] at hl
  simp only [Option.some.injEq, Fin.cast_mk] at hl
  simp only [indexed, List.getElem_ofFn, f]
  exact Prod.ext hl.symm rfl

private theorem noBlock_iff (μ : Equiv.Perm Person) :
    OMA.S_oeis_a351413.IsStable instance8 μ ↔ ∀ i j, ¬ Blocks (i, μ i) (j, μ j) := by
  constructor
  · intro h i j
    simpa [OMA.S_oeis_a351413.IsStable, Blocks, instance8] using h i (μ j)
  · intro h i w
    simpa [OMA.S_oeis_a351413.IsStable, Blocks, instance8] using h i (μ.symm w)

private theorem stable_to_mem (μ : Equiv.Perm Person) (hs : OMA.S_oeis_a351413.IsStable instance8 μ) :
    indexed μ ∈ stableLists := by
  apply mem_extend.mpr
  refine ⟨map_fst_indexed _, ?_, by simp⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [indexed, List.getElem_ofFn]
  have h := (noBlock_iff μ).mp hs
  refine ⟨fun heq => ?_, h _ _, h _ _⟩
  exact (Nat.ne_of_lt hij) (congrArg Fin.val (μ.injective heq)).symm

private theorem perm_of_mem {l : List Match} (hl : l ∈ stableLists) :
    ∃ μ : Equiv.Perm Person, OMA.S_oeis_a351413.IsStable instance8 μ ∧ indexed μ = l := by
  obtain ⟨hfst, hpair, _⟩ := mem_extend.mp hl
  obtain ⟨f, rfl⟩ := list_is_indexed hfst
  have compat (i j : Person) (hne : i ≠ j) : Compatible (i, f i) (j, f j) := by
    have hord := List.pairwise_iff_getElem.mp hpair
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh := hord i.val j.val (by simpa only [indexed, List.length_ofFn] using i.isLt)
        (by simpa only [indexed, List.length_ofFn] using j.isLt) hij
      exact Compatible.flip (by simpa only [indexed, List.getElem_ofFn] using hh)
    · have hh := hord j.val i.val (by simpa only [indexed, List.length_ofFn] using j.isLt)
        (by simpa only [indexed, List.length_ofFn] using i.isLt) hji
      simpa only [indexed, List.getElem_ofFn] using hh
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hne
    exact (compat i j hne).1 h
  let μ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨μ, (noBlock_iff μ).mpr ?_, rfl⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [Blocks]
  · exact (compat i j h).2.1

private theorem count : OMA.S_oeis_a351413.numStable instance8 = 268 := by
  let s := stableLists.toFinset
  let f : {μ : Equiv.Perm Person // OMA.S_oeis_a351413.IsStable instance8 μ} → ↥s :=
    fun μ => ⟨indexed μ.val, List.mem_toFinset.mpr (stable_to_mem μ.val μ.property)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v he
      apply Subtype.ext
      apply Equiv.ext
      exact congrFun (indexed_injective (congrArg Subtype.val he))
    · intro l
      obtain ⟨μ, hμ, he⟩ := perm_of_mem (List.mem_toFinset.mp l.property)
      exact ⟨⟨μ, hμ⟩, Subtype.ext he⟩
  change Nat.card _ = 268
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (List.toFinset_card_of_nodup noDupCertificate.down).trans sizeCertificate.down

end OMA.XorMatching

theorem OMA.solution : OMA.R_oeis_a351413_R1.H1 := by
  refine ⟨OMA.XorMatching.instance8, ?_, OMA.XorMatching.count⟩
  change ∀ m w : Fin 8,
    (OMA.XorMatching.instance8.1 m w : ℕ) + (OMA.XorMatching.instance8.2 w m : ℕ) = 7
  decide +kernel

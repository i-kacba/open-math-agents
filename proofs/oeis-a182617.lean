import OMAStatements.S_oeis_a182617

-- Problem: A182617: Number of toothpicks in a toothpick spiral around n cells on hexagonal net.
-- Upstream: formal-conjectures statements/oeis-a182617.lean:0 (declaration OMA.S_oeis_a182617.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a182617

namespace A182617

/-- Shell, side, and position in the alternating inner and outer vertices. -/
private structure Phase where
  ring : ℕ
  side : Fin 6
  offset : ℕ
  outer : Bool
  bound : offset ≤ ring
  outer_bound : outer = true → offset < ring

private def bp (r : ℕ) (k : Fin 6) (j : ℕ) (h : j ≤ r) : Phase :=
  ⟨r, k, j, false, h, by simp⟩

private def ap (r : ℕ) (k : Fin 6) (j : ℕ) (h : j < r) : Phase :=
  ⟨r, k, j, true, h.le, fun _ => h⟩

private def rotate (k : Fin 6) (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1 + 1
  let y := p.2 - 1
  ![(x - 1, y + 1), (-y - 1, x + y + 1), (-x - y - 1, x + 1),
    (-x - 1, -y + 1), (y - 1, -x - y + 1), (x + y - 1, -x + 1)] k

private def baseB (r j : ℕ) : ℤ × ℤ := (-(r : ℤ) + 2 * j, -(r : ℤ) - j)

private def baseA (r j : ℕ) : ℤ × ℤ := (1 - (r : ℤ) + 2 * j, -(r : ℤ) - j - 1)

private def point (p : Phase) : ℤ × ℤ :=
  rotate p.side (if p.outer then baseA p.ring p.offset else baseB p.ring p.offset)

/-- A full shell contains six sides of `2*r+1` vertices. -/
private def start (r : ℕ) : ℕ := 6 * r ^ 2

private def time (p : Phase) : ℕ :=
  start p.ring + p.side.val * (2 * p.ring + 1) + 2 * p.offset + p.outer.toNat

private def heading (p : Phase) : Fin 6 :=
  if p.outer then p.side - 1 else
    if 0 < p.ring ∧ p.side = 0 ∧ p.offset = 0 then 4 else p.side

private lemma rotate_add (k i : Fin 6) (q : ℤ × ℤ) :
    rotate k (q + dvec i) = rotate k q + dvec (k + i) := by
  rcases q with ⟨x, y⟩
  fin_cases k <;> fin_cases i <;> simp [rotate, dvec, Prod.mk.injEq] <;> omega

private lemma rotate_comp (k i : Fin 6) (q : ℤ × ℤ) :
    rotate k (rotate i q) = rotate (k + i) q := by
  rcases q with ⟨x, y⟩
  fin_cases k <;> fin_cases i <;> simp [rotate, Prod.mk.injEq] <;> omega

set_option maxHeartbeats 2000000 in
private lemma point_injective : Function.Injective point := by
  intro p q h
  rcases p with ⟨r, k, j, b, hj, hbj⟩
  rcases q with ⟨s, l, i, c, hi, hci⟩
  fin_cases k <;> fin_cases l <;> cases b <;> cases c <;>
    simp [point, rotate, baseB, baseA, Prod.mk.injEq] at h <;> simp at hbj hci <;>
    first
    | omega
    | (have hrs : r = s := by omega
       have hji : j = i := by omega
       cases hrs
       cases hji
       rfl)

private lemma start_succ (r : ℕ) : start (r + 1) = start r + 6 * (2 * r + 1) := by
  dsimp [start]
  ring

private lemma start_mono : StrictMono start := by
  intro r s hrs
  unfold start
  gcongr

private lemma local_bound (p : Phase) : 2 * p.offset + p.outer.toNat < 2 * p.ring + 1 := by
  have h₁ := p.bound
  cases hb : p.outer
  · simp
    omega
  · have h₂ := p.outer_bound hb
    simp
    omega

private lemma time_bounds (p : Phase) : start p.ring ≤ time p ∧ time p < start (p.ring + 1) := by
  refine ⟨by unfold time; omega, ?_⟩
  rw [start_succ]
  have h := local_bound p
  have hk := p.side.isLt
  have hm := Nat.mul_le_mul_right (2 * p.ring + 1) (show p.side.val + 1 ≤ 6 by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  unfold time
  omega

private lemma time_lt_ring {p q : Phase} (h : p.ring < q.ring) : time p < time q :=
  (time_bounds p).2.trans_le ((start_mono.monotone (Nat.succ_le_of_lt h)).trans (time_bounds q).1)

private lemma time_lt_side {p q : Phase} (hr : p.ring = q.ring) (h : p.side.val < q.side.val) :
    time p < time q := by
  have hp := local_bound p
  have hm := Nat.mul_le_mul_right (2 * p.ring + 1) (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hm
  unfold time
  rw [← hr]
  omega

private lemma phase_of_time (t : ℕ) : ∃ p : Phase, time p = t := by
  let r := Nat.sqrt (t / 6)
  have hlow : start r ≤ t := by
    have h := Nat.sqrt_le' (t / 6)
    unfold start r
    omega
  have hhigh : t < start (r + 1) := by
    have h := Nat.lt_succ_sqrt' (t / 6)
    change t / 6 < (r + 1)^2 at h
    unfold start
    omega
  let d := t - start r
  have hd₀ : start r + d = t := by dsimp [d]; omega
  let w := 2 * r + 1
  let q := d % w
  have hd : d < 6 * w := by rw [start_succ] at hhigh; dsimp [d,w]; omega
  have hk : d / w < 6 := (Nat.div_lt_iff_lt_mul (by dsimp [w]; omega)).2 (by simpa [Nat.mul_comm] using hd)
  have hq : q < w := Nat.mod_lt d (by dsimp [w]; omega)
  have he : q + w * (d / w) = d := Nat.mod_add_div d w
  have heq : 2 * (q / 2) + q % 2 = q := by omega
  refine ⟨⟨r, ⟨d / w, hk⟩, q / 2, q % 2 = 1, ?_, ?_⟩, ?_⟩
  · dsimp [w] at hq
    omega
  · simp only [decide_eq_true_eq]
    intro hb
    dsimp [w] at hq
    omega
  · change start r + (d / w) * w + 2 * (q / 2) + (decide (q % 2 = 1)).toNat = t
    rw [Nat.mul_comm (d / w) w]
    by_cases hb : q % 2 = 1
    · simp [hb]; omega
    · simp [hb]; omega

private lemma baseA_step (r j : ℕ) : baseA r j + dvec 0 = baseB r (j + 1) := by
  ext <;> simp [baseA, baseB, dvec] <;> omega

private lemma baseB_step (r j : ℕ) : baseB r j + dvec 5 = baseA r j := by
  ext <;> simp [baseA, baseB, dvec] <;> omega

private lemma base_corner (r : ℕ) : baseB r r + dvec 1 = rotate 1 (baseB r 0) := by
  ext <;> simp [baseB, dvec, rotate] <;> omega

private lemma last_left (r : ℕ) : rotate 5 (baseB r r) + dvec 0 = rotate 0 (baseB r 0) := by
  ext <;> simp [baseB, dvec, rotate] <;> omega

private lemma last_right (r : ℕ) :
    rotate 5 (baseB r r) + dvec 4 = rotate 0 (baseB (r + 1) 0) := by
  ext <;> simp [baseB, dvec, rotate] <;> omega

private lemma inner_left (r j : ℕ) (h : 0 < r) (hj : 0 < j) :
    baseB r j + dvec 1 = baseA (r - 1) (j - 1) := by
  ext <;> simp [baseB, baseA, dvec, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ j)] <;> omega

private lemma first_left (r : ℕ) (h : 0 < r) :
    baseB r 0 + dvec 1 = rotate 5 (baseB (r - 1) (r - 1)) := by
  ext <;> simp [baseB, dvec, rotate, Nat.cast_sub (by omega : 1 ≤ r)] <;> omega

private lemma time_injective : Function.Injective time := by
  intro p q h
  have hr : p.ring = q.ring := by
    rcases lt_trichotomy p.ring q.ring with hlt | heq | hgt
    · exact ((time_lt_ring hlt).ne h).elim
    · exact heq
    · exact ((time_lt_ring hgt).ne h.symm).elim
  have hk : p.side = q.side := by
    apply Fin.ext
    rcases lt_trichotomy p.side.val q.side.val with hlt | heq | hgt
    · exact ((time_lt_side hr hlt).ne h).elim
    · exact heq
    · exact ((time_lt_side hr.symm hgt).ne h.symm).elim
  unfold time at h
  rw [hr, hk] at h
  have hh : 2 * p.offset + p.outer.toNat = 2 * q.offset + q.outer.toNat := by omega
  rcases p with ⟨r,k,j,b,_,_⟩
  rcases q with ⟨s,l,i,c,_,_⟩
  cases b <;> cases c <;> simp at hr hk hh <;> first | omega | congr 1

private lemma step_left {p q : Phase} {l : List (ℤ × ℤ)}
    (hd : heading q = heading p + 1)
    (hp : point q = point p + dvec (heading p + 1))
    (hf : point q ∉ l) :
    step (point p, heading p, l) = (point q, heading q, point q :: l) := by
  have h : point p + dvec (heading p + 1) ∉ l := by rwa [← hp]
  dsimp only [step]
  rw [if_neg h, ← hp, ← hd]

private lemma step_right {p q : Phase} {l : List (ℤ × ℤ)}
    (hd : heading q = heading p - 1)
    (hp : point q = point p + dvec (heading p - 1))
    (hf : point p + dvec (heading p + 1) ∈ l) :
    step (point p, heading p, l) = (point q, heading q, point q :: l) := by
  dsimp only [step]
  rw [if_pos hf, ← hp, ← hd]

/-- The first and last vertices of a shell are the only exceptional turns. -/
private lemma phase_step (p : Phase) (l : List (ℤ × ℤ))
    (vis : ∀ v, v ∈ l ↔ ∃ q : Phase, time q ≤ time p ∧ point q = v) :
    ∃ q : Phase, time q = time p + 1 ∧
      step (point p, heading p, l) = (point q, heading q, point q :: l) := by
  have fresh {q : Phase} (h : time p < time q) : point q ∉ l := by
    intro hseen
    obtain ⟨z,hz,he⟩ := (vis _).1 hseen
    exact (not_le_of_gt h) (point_injective he ▸ hz)
  rcases p with ⟨r,k,j,b,hj,hb⟩
  cases b
  · have hp : (⟨r,k,j,false,hj,hb⟩ : Phase) = bp r k j hj := rfl
    rw [hp] at fresh vis ⊢
    by_cases hlt : j < r
    · let q := ap r k j hlt
      have ht : time q = time (bp r k j hj) + 1 := by simp [q, time, bp, ap]
      refine ⟨q, ht, ?_⟩
      have hmove : point q = point (bp r k j hj) + dvec (k - 1) := by
        change rotate k (baseA r j) = rotate k (baseB r j) + dvec (k - 1)
        rw [← baseB_step, rotate_add, show (5 : Fin 6) = -1 by decide, ← sub_eq_add_neg]
      by_cases hspecial : 0 < r ∧ k = 0 ∧ j = 0
      · obtain ⟨_, rfl, rfl⟩ := hspecial
        have hhead : heading (bp r 0 0 hj) = 4 := by simp [heading, bp, show 0 < r by omega]
        refine step_left (q := q) ?_ ?_ (fresh (by omega))
        · rw [hhead]
          rfl
        · rw [hhead]
          exact hmove
      · have hh : heading (bp r k j hj) = k := by simp [heading, bp, hspecial]
        have hback : point (bp r k j hj) + dvec (k + 1) ∈ l := by
          apply (vis _).2
          by_cases hj0 : j = 0
          · subst j
            let z := bp (r - 1) (k + 5) (r - 1) le_rfl
            refine ⟨z, (time_lt_ring (p := z) (q := bp r k 0 hj) (by dsimp [z,bp]; omega)).le, ?_⟩
            change rotate (k + 5) (baseB (r - 1) (r - 1)) =
              rotate k (baseB r 0) + dvec (k + 1)
            rw [← rotate_comp, ← first_left r (by omega), rotate_add]
          · let z := ap (r - 1) k (j - 1) (by omega)
            refine ⟨z, (time_lt_ring (p := z) (q := bp r k j hj) (by dsimp [z,ap,bp]; omega)).le, ?_⟩
            change rotate k (baseA (r - 1) (j - 1)) = rotate k (baseB r j) + dvec (k + 1)
            rw [← inner_left r j (by omega) (by omega), rotate_add]
        apply step_right (q := q)
        · rw [hh]
          rfl
        · rwa [hh]
        · rwa [hh]
    · have heq : j = r := by omega
      subst j
      have hh : heading (bp r k r hj) = k := by
        simp only [heading, bp, Bool.false_eq_true, ↓reduceIte]
        exact if_neg (by omega)
      by_cases hk : k.val < 5
      · let q := bp r (k + 1) 0 (Nat.zero_le _)
        have hval : (k + 1).val = k.val + 1 := by
          change (k.val + 1) % 6 = k.val + 1
          exact Nat.mod_eq_of_lt (by omega)
        have ht : time q = time (bp r k r hj) + 1 := by
          simp only [q, time, bp, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, hval,
            Nat.add_mul, Nat.one_mul]
          omega
        refine ⟨q, ht, ?_⟩
        apply step_left (q := q)
        · rw [hh]
          have hnz : k + 1 ≠ 0 := by
            intro h
            have hz := congrArg Fin.val h
            change (k + 1).val = 0 at hz
            omega
          simp [heading,q,bp,hnz]
        · rw [hh]
          change rotate (k + 1) (baseB r 0) = rotate k (baseB r r) + dvec (k + 1)
          rw [← rotate_comp, ← base_corner, rotate_add]
        · exact fresh (by omega)
      · have hk5 : k = 5 := Fin.ext (by have := k.isLt; omega)
        subst k
        let q := bp (r + 1) 0 0 (Nat.zero_le _)
        have ht : time q = time (bp r 5 r hj) + 1 := by
          simp [q,time,bp,start_succ]
          omega
        refine ⟨q,ht,?_⟩
        apply step_right (q := q)
        · rw [hh]
          simp [q, heading,bp]
        · rw [hh]
          exact (last_right r).symm
        · rw [hh]
          rw [show (5 : Fin 6) + 1 = 0 by decide]
          refine (vis _).2 ⟨bp r 0 0 (Nat.zero_le _), ?_, (last_left r).symm⟩
          exact (time_lt_side (p := bp r 0 0 _) (q := bp r 5 r hj) rfl (by change (0 : ℕ) < 5; decide)).le
  · have hp : (⟨r,k,j,true,hj,hb⟩ : Phase) = ap r k j (hb rfl) := rfl
    rw [hp] at fresh ⊢
    let q := bp r k (j + 1) (Nat.succ_le_of_lt (hb rfl))
    have ht : time q = time (ap r k j (hb rfl)) + 1 := by
      simp [time,q,bp,ap]
      omega
    refine ⟨q, ht, ?_⟩
    apply step_left (q := q)
    · simp [q,heading,bp,ap]
    · have hh : heading (ap r k j (hb rfl)) + 1 = k := by simp [heading,ap]
      rw [hh]
      change rotate k (baseB r (j + 1)) = rotate k (baseA r j) + dvec k
      rw [← baseA_step, rotate_add, add_zero]
    · exact fresh (by omega)

private def Seen (t : ℕ) (v : ℤ × ℤ) : Prop :=
  ∃ p : Phase, time p ≤ t ∧ point p = v

private lemma walk_succ (t : ℕ) : walk (t + 1) = step (walk t) := by
  unfold walk
  rw [Function.iterate_succ_apply']

private lemma walk_at (t : ℕ) (p : Phase) (ht : time p = t) :
    (walk t).1 = point p ∧ (walk t).2.1 = heading p ∧
      ∀ v, v ∈ (walk t).2.2 ↔ Seen t v := by
  induction t generalizing p with
  | zero =>
    let p₀ := bp 0 0 0 (by decide)
    have hcopy : p = p₀ := time_injective (ht.trans (show time p₀ = 0 by rfl).symm)
    subst p
    refine ⟨rfl, rfl, ?_⟩
    intro v
    change v ∈ [(0, 0)] ↔ Seen 0 v
    constructor
    · intro h
      have hv : v = (0, 0) := List.mem_singleton.1 h
      exact ⟨p₀, by decide, hv.symm⟩
    · rintro ⟨q,hq,hv⟩
      have hcopy : q = p₀ := time_injective (Nat.le_zero.mp hq)
      subst q
      exact List.mem_singleton.2 hv.symm
  | succ t ih =>
    obtain ⟨q,hq⟩ := phase_of_time t
    obtain ⟨hpoint,hheading,hseen⟩ := ih q hq
    let l := (walk t).2.2
    have hv : ∀ v, v ∈ l ↔ ∃ z : Phase, time z ≤ time q ∧ point z = v := by
      intro v
      simpa only [l, Seen, hq] using hseen v
    obtain ⟨z,hz,hstep⟩ := phase_step q l hv
    have hcopy : p = z := time_injective (by omega)
    subst p
    have hwalk : walk t = (point q, heading q, l) := Prod.ext hpoint (Prod.ext hheading rfl)
    rw [walk_succ, hwalk, hstep]
    refine ⟨rfl,rfl,?_⟩
    intro v
    change v ∈ point z :: l ↔ Seen (t + 1) v
    rw [List.mem_cons]
    constructor
    · rintro (hv | hv)
      · exact ⟨z, by omega, hv.symm⟩
      · obtain ⟨w,hw,hp⟩ := (hseen v).1 hv
        exact ⟨w, by omega, hp⟩
    · rintro ⟨w,hw,hp⟩
      by_cases hwt : time w ≤ t
      · exact Or.inr ((hseen v).2 ⟨w,hwt,hp⟩)
      · have he : w = z := time_injective (by omega)
        subst w
        exact Or.inl hp.symm

private lemma seen_iff (t : ℕ) (v : ℤ × ℤ) :
    v ∈ (walk t).2.2 ↔ Seen t v := by
  obtain ⟨p,hp⟩ := phase_of_time t
  exact (walk_at t p hp).2.2 v

private def shiftSide (k : Fin 6) (p : Phase) : Phase :=
  { p with side := k + p.side }

private def localPoint (p : Phase) : ℤ × ℤ :=
  if p.outer then baseA p.ring p.offset else baseB p.ring p.offset

private lemma point_shift (k : Fin 6) (p : Phase) :
    point (shiftSide k p) = rotate k (point p) := by
  exact (rotate_comp k p.side (localPoint p)).symm

private def Closed (t : ℕ) (c : ℤ × ℤ) : Prop :=
  ∀ i : Fin 6, Seen t (c + dvec i)

private lemma seen_mono {t t' : ℕ} (h : t ≤ t') {v : ℤ × ℤ} (hv : Seen t v) :
    Seen t' v := by
  obtain ⟨p,hp,hv⟩ := hv
  exact ⟨p,hp.trans h,hv⟩

private lemma unseen {t : ℕ} {p : Phase} (h : t < time p) : ¬ Seen t (point p) := by
  rintro ⟨q,hq,hqp⟩
  exact (not_le_of_gt h) (point_injective hqp ▸ hq)

private lemma offset_lift (p q : Phase) (i d : Fin 6)
    (h : localPoint p + dvec i + dvec d = point q) :
    point p + dvec (p.side + i) + dvec (p.side + d) =
      point (shiftSide p.side q) := by
  rw [point_shift, ← h, rotate_add, rotate_add]
  rfl

private lemma early_vertex (p q : Phase) (i d : Fin 6)
    (ht : time (shiftSide p.side q) ≤ time p)
    (h : localPoint p + dvec i + dvec d = point q) :
    Seen (time p) (point p + dvec (p.side + i) + dvec (p.side + d)) := by
  exact ⟨shiftSide p.side q, ht, (offset_lift p q i d h).symm⟩

private lemma late_vertex (p q : Phase) (i d : Fin 6)
    (ht : time p < time (shiftSide p.side q))
    (h : localPoint p + dvec i + dvec d = point q) :
    ¬ Closed (time p) (point p + dvec (p.side + i)) := by
  intro hc
  have hh := hc (p.side + d)
  rw [offset_lift p q i d h] at hh
  exact unseen ht hh

private lemma shift_prev_side {k : Fin 6} (hk : k ≠ 0) :
    (k + 5).val < k.val := by
  fin_cases k <;> simp_all

private lemma shift_next_side {k : Fin 6} (hk : k ≠ 5) :
    k.val < (k + 1).val := by
  fin_cases k <;> simp_all

private def shade (v : ℤ × ℤ) : ℤ := (v.1 - v.2) % 3

private lemma point_shade (p : Phase) : shade (point p) ≠ 1 := by
  rcases p with ⟨r,k,j,b,h,hb⟩
  fin_cases k <;> cases b <;> simp [point, shade, rotate, baseA, baseB] <;> omega

private lemma closed_shade {t : ℕ} {c : ℤ × ℤ} (h : Closed t c) : shade c = 1 := by
  rcases c with ⟨x,y⟩
  obtain ⟨p,_,hp⟩ := h 0
  obtain ⟨q,_,hq⟩ := h 1
  have hp' := point_shade p
  have hq' := point_shade q
  rw [hp] at hp'
  rw [hq] at hq'
  simp [shade, dvec] at hp' hq' ⊢
  omega

set_option maxHeartbeats 1000000 in
private lemma offset_shade (p : Phase) (i : Fin 6)
    (h : shade (point p + dvec (p.side + i)) = 1) :
    if p.outer then i = 1 ∨ i = 3 ∨ i = 5 else i = 0 ∨ i = 2 ∨ i = 4 := by
  rcases p with ⟨r,k,j,b,hj,hb⟩
  fin_cases k <;> fin_cases i <;> cases b <;>
    simp [point, shade, rotate, baseA, baseB, dvec] at h ⊢ <;> omega

private lemma dvec_opposite (i : Fin 6) : dvec (i + 3) = -dvec i := by
  fin_cases i <;> decide

private lemma adjacent_offset (p : Phase) (c : ℤ × ℤ)
    (h : ∃ i : Fin 6, c + dvec i = point p) :
    ∃ i : Fin 6, c = point p + dvec (p.side + i) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i + 3 - p.side, ?_⟩
  have hk : p.side + (i + 3 - p.side) = i + 3 := by abel
  rw [hk, dvec_opposite, ← hi, add_neg_cancel_right]

private def Eligible (p : Phase) : Prop :=
  p.outer = false ∧ (p.side ≠ 0 ∨ p.offset ≠ 0) ∧ (p.offset < p.ring ∨ p.side = 5)

private def center (p : Phase) : ℤ × ℤ := point p + dvec (p.side + 2)

private lemma outer_never_last (r : ℕ) (k : Fin 6) (j : ℕ) (hj : j < r) (i : Fin 6)
    (hi : i = 1 ∨ i = 3 ∨ i = 5) :
    ¬ Closed (time (ap r k j hj)) (point (ap r k j hj) + dvec (k + i)) := by
  have hcost : time (ap r k j hj) < time (shiftSide k (bp r 0 (j + 1) (by omega))) := by
    simp [ap, bp, time, shiftSide]
    omega
  rcases hi with rfl | rfl | rfl
  · apply late_vertex (ap r k j hj) (bp r 0 (j + 1) (by omega)) 1 5 hcost
    ext <;> simp [localPoint, ap, point, bp, rotate, baseA, baseB, dvec] <;> omega
  · apply late_vertex (ap r k j hj) (bp (r + 1) 0 j (by omega)) 3 3 (time_lt_ring (by dsimp [ap, bp, shiftSide]; omega))
    ext <;> simp [localPoint, ap, point, bp, rotate, baseA, baseB, dvec] <;> omega
  · apply late_vertex (ap r k j hj) (bp r 0 (j + 1) (by omega)) 5 1 hcost
    ext <;> simp [localPoint, ap, point, bp, rotate, baseA, baseB, dvec] <;> omega

private lemma inner_wrong_offset (r : ℕ) (k : Fin 6) (j : ℕ) (hj : j ≤ r) (i : Fin 6)
    (hi : i = 0 ∨ i = 4) :
    ¬ Closed (time (bp r k j hj)) (point (bp r k j hj) + dvec (k + i)) := by
  by_cases hlt : j < r
  · rcases hi with rfl | rfl
    · apply late_vertex (bp r k j hj) (bp r 0 (j + 1) (by omega)) 0 5
      · simp [time, bp, shiftSide] <;> omega
      · ext <;> simp [localPoint, point, bp, rotate, baseB, dvec] <;> omega
    · apply late_vertex (bp r k j hj) (ap r 0 j hlt) 4 0
      · simp [time, bp, ap, shiftSide]
      · ext <;> simp [localPoint, point, bp, ap, rotate, baseA, baseB, dvec] <;> omega
  · have : j = r := by omega
    subst j
    have htime : time (bp r k r hj) < time (shiftSide k (bp (r + 1) 1 0 (by omega))) :=
      time_lt_ring (by dsimp [bp, shiftSide]; omega)
    rcases hi with rfl | rfl
    · apply late_vertex (bp r k r hj) (bp (r + 1) 1 0 (by omega)) 0 4 htime
      ext <;> simp [localPoint, point, bp, rotate, baseB, dvec] <;> omega
    · apply late_vertex (bp r k r hj) (bp (r + 1) 1 0 (by omega)) 4 0 htime
      ext <;> simp [localPoint, point, bp, rotate, baseB, dvec] <;> omega

private lemma core_center (k : Fin 6) : center (bp 0 k 0 le_rfl) = (-1, 1) := by
  fin_cases k <;> decide

private lemma core_vertex (i : Fin 6) : point (bp 0 (i + 1) 0 le_rfl) = (-1, 1) + dvec i := by
  fin_cases i <;> decide

private lemma center_touches (p : Phase) : center p + dvec (p.side + 5) = point p := by
  rcases p with ⟨r,k,j,b,hj,hb⟩
  fin_cases k <;> ext <;> simp [center,dvec] <;> omega

private lemma center_not_ready (r : ℕ) (k : Fin 6) (j : ℕ) (hj : j ≤ r)
    (h : ¬ Eligible (bp r k j hj)) :
    ¬ Closed (time (bp r k j hj)) (center (bp r k j hj)) := by
  by_cases hr : r = 0
  · subst r
    have hj₀ : j = 0 := by omega
    subst j
    have hk : k ≠ 5 := by
      intro hk
      subst k
      exact h ⟨rfl,Or.inl (by change (5 : Fin 6) ≠ 0; decide),Or.inr rfl⟩
    rw [core_center]
    intro hon
    have hseen := hon 4
    rw [← core_vertex] at hseen
    exact unseen (time_lt_side (p := bp 0 k 0 hj) (q := bp 0 (4 + 1) 0 le_rfl) rfl
      (by have := k.isLt; change k.val < 5; omega)) hseen
  by_cases h₁ : k = 0 ∧ j = 0
  · rcases h₁ with ⟨rfl,rfl⟩
    apply late_vertex (bp r 0 0 hj) (bp r 5 r le_rfl) 2 4
    · exact time_lt_side rfl (by change (0 : ℕ) < 5; decide)
    · ext <;> simp [localPoint,point,bp,rotate,baseB,dvec] <;> omega
  have hjr : j = r := by
    by_contra hh
    exact h ⟨rfl, not_and_or.1 h₁, Or.inl (by change j < r; omega)⟩
  subst j
  have hk : k ≠ 5 := by
    intro hk
    exact h ⟨rfl, not_and_or.1 h₁, Or.inr hk⟩
  apply late_vertex (bp r k r hj) (bp r 1 0 (Nat.zero_le _)) 2 0
  · exact time_lt_side rfl (shift_next_side hk)
  · ext <;> simp [localPoint, point, bp, rotate, baseB,dvec] <;> omega

private lemma center_ready (r : ℕ) (k : Fin 6) (j : ℕ) (hj : j ≤ r)
    (h : Eligible (bp r k j hj)) :
    Closed (time (bp r k j hj)) (center (bp r k j hj)) := by
  by_cases hr : r = 0
  · subst r
    have hj₀ : j = 0 := by omega
    subst j
    have hk : k = 5 := by simpa [Eligible,bp] using h.2.2
    subst k
    rw [core_center]
    intro i
    exact ⟨bp 0 (i + 1) 0 le_rfl, by
      have hb := (i + 1).isLt
      simp [time,bp,start]
      omega, core_vertex i⟩
  intro d
  obtain ⟨i,hi⟩ : ∃ i : Fin 6, d = k + i := ⟨d - k, by abel⟩
  rw [hi]
  clear hi d
  change Seen (time (bp r k j hj)) (point (bp r k j hj) + dvec (k + 2) + dvec (k + i))
  by_cases hz : j = 0
  · subst j
    have hk : k ≠ 0 := by simpa [Eligible,bp] using h.2.1
    fin_cases i
    · apply early_vertex (bp r k 0 hj) (bp (r - 1) 5 (r - 1) le_rfl) 2 0
      · exact (time_lt_ring (by dsimp [bp,shiftSide]; omega)).le
      · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec,Nat.cast_sub (by omega : 1 ≤ r)] <;> omega
    · by_cases hr₁ : r = 1
      · subst r
        apply early_vertex (bp 1 k 0 hj) (bp 0 4 0 le_rfl) 2 1
        · exact (time_lt_ring (by change (0 : ℕ) < 1; decide)).le
        · change baseB 1 0 + dvec 2 + dvec 1 = rotate 4 (baseB 0 0)
          decide
      · apply early_vertex (bp r k 0 hj) (ap (r - 1) 5 (r - 2) (by omega)) 2 1
        · exact (time_lt_ring (by dsimp [ap,bp,shiftSide]; omega)).le
        · ext <;> simp [localPoint,point,bp,ap,baseA,baseB,rotate,dvec,
            Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)] <;> omega
    · apply early_vertex (bp r k 0 hj) (bp r 5 (r - 1) (by omega)) 2 2
      · apply le_of_lt
        apply time_lt_side
        · rfl
        · exact shift_prev_side hk
      · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec,Nat.cast_sub (by omega : 1 ≤ r)] <;> omega
    · apply early_vertex (bp r k 0 hj) (ap r 5 (r - 1) (by omega)) 2 3
      · apply le_of_lt
        apply time_lt_side
        · rfl
        · exact shift_prev_side hk
      · ext <;> simp [localPoint,point,bp,ap,baseA,baseB,rotate,dvec,
          Nat.cast_sub (by omega : 1 ≤ r)] <;> omega
    · apply early_vertex (bp r k 0 hj) (bp r 5 r le_rfl) 2 4
      · apply le_of_lt
        apply time_lt_side
        · rfl
        · exact shift_prev_side hk
      · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec] <;> omega
    · exact ⟨bp r k 0 hj,le_rfl,(center_touches (bp r k 0 hj)).symm⟩
  · fin_cases i
    · by_cases hlt : j < r
      · apply early_vertex (bp r k j hj) (ap (r - 1) 0 (j - 1) (by omega)) 2 0
        · exact (time_lt_ring (by dsimp [ap,bp,shiftSide]; omega)).le
        · ext <;> simp [localPoint,point,bp,ap,baseA,baseB,rotate,dvec,
            Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ j)] <;> omega
      · have hjr : j = r := by omega
        have hk : k = 5 := by
          rcases h.2.2 with hlt' | hk
          · exact (hlt hlt').elim
          · exact hk
        subst j
        subst k
        apply early_vertex (bp r 5 r hj) (bp r 1 0 (Nat.zero_le _)) 2 0
        · apply le_of_lt
          apply time_lt_side
          · rfl
          · change (0 : ℕ) < 5
            decide
        · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec] <;> omega
    · apply early_vertex (bp r k j hj) (bp (r - 1) 0 (j - 1) (by omega)) 2 1
      · exact (time_lt_ring (by dsimp [bp,shiftSide]; omega)).le
      · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec,
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ j)] <;> omega
    · by_cases hj₁ : j = 1
      · subst j
        apply early_vertex (bp r k 1 hj) (bp (r - 1) 5 (r - 1) le_rfl) 2 2
        · exact (time_lt_ring (by dsimp [bp,shiftSide]; omega)).le
        · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec,Nat.cast_sub (by omega : 1 ≤ r)] <;> omega
      · apply early_vertex (bp r k j hj) (ap (r - 1) 0 (j - 2) (by omega)) 2 2
        · exact (time_lt_ring (by dsimp [ap,bp,shiftSide]; omega)).le
        · ext <;> simp [localPoint,point,bp,ap,baseA,baseB,rotate,dvec,
            Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ j)] <;> omega
    · apply early_vertex (bp r k j hj) (bp r 0 (j - 1) (by omega)) 2 3
      · simp [time,bp,shiftSide] <;> omega
      · ext <;> simp [localPoint,point,bp,baseB,rotate,dvec,Nat.cast_sub (by omega : 1 ≤ j)] <;> omega
    · apply early_vertex (bp r k j hj) (ap r 0 (j - 1) (by omega)) 2 4
      · simp [time,bp,ap,shiftSide] <;> omega
      · ext <;> simp [localPoint,point,bp,ap,baseA,baseB,rotate,dvec,
          Nat.cast_sub (by omega : 1 ≤ j)] <;> omega
    · exact ⟨bp r k j hj,le_rfl,(center_touches (bp r k j hj)).symm⟩

/-- A cell closes at its last vertex, which determines its centre and shell position. -/
private lemma event_iff (p : Phase) (c : ℤ × ℤ) :
    (Closed (time p) c ∧ ∃ i : Fin 6, c + dvec i = point p) ↔
      Eligible p ∧ c = center p := by
  constructor
  · rintro ⟨hc,htouch⟩
    obtain ⟨i,rfl⟩ := adjacent_offset p c htouch
    have hi := offset_shade p i (closed_shade hc)
    rcases p with ⟨r,k,j,b,hj,hb⟩
    cases b
    · change i = 0 ∨ i = 2 ∨ i = 4 at hi
      by_cases h₂ : i = 2
      · subst i
        change Closed (time (bp r k j hj)) (center (bp r k j hj)) at hc
        exact ⟨by
          by_contra hn
          exact center_not_ready r k j hj hn hc, rfl⟩
      · have hi' : i = 0 ∨ i = 4 := by
          rcases hi with hl | hm | hr
          · exact Or.inl hl
          · exact (h₂ hm).elim
          · exact Or.inr hr
        exact (inner_wrong_offset r k j hj i hi' hc).elim
    · change i = 1 ∨ i = 3 ∨ i = 5 at hi
      exact (outer_never_last r k j (hb rfl) i hi hc).elim
  · rintro ⟨hp,rfl⟩
    have ht : ∃ i : Fin 6, center p + dvec i = point p := ⟨p.side + 5,center_touches p⟩
    rcases p with ⟨r,k,j,b,hj,hb⟩
    cases b
    · exact ⟨center_ready r k j hj hp,ht⟩
    · have h := hp.1
      contradiction

private lemma closed_iff (t : ℕ) (c : ℤ × ℤ) :
    Closed t c ↔ ∃ p : Phase, Eligible p ∧ time p ≤ t ∧ center p = c := by
  constructor
  · intro h
    choose v hv hpoint using h
    obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
      (fun i => time (v i)) Finset.univ_nonempty
    have hclosed : Closed (time (v i)) c := by
      intro j
      exact ⟨v j, hmax j (Finset.mem_univ _), hpoint j⟩
    obtain ⟨he,hc⟩ := (event_iff (v i) c).1 ⟨hclosed,⟨i,(hpoint i).symm⟩⟩
    exact ⟨v i, he, hv i, hc.symm⟩
  · rintro ⟨p,hp,ht,rfl⟩
    have hc := ((event_iff p (center p)).2 ⟨hp,rfl⟩).1
    exact fun i => seen_mono ht (hc i)

private lemma center_inj : Set.InjOn center {p | Eligible p} := by
  intro p hp q hq heq
  have h₁ : Closed (time p) (center p) := ((event_iff p _).2 ⟨hp,rfl⟩).1
  have h₂ : Closed (time q) (center q) := ((event_iff q _).2 ⟨hq,rfl⟩).1
  apply time_injective
  rcases lt_trichotomy (time p) (time q) with ht | ht | ht
  · apply (unseen ht).elim
    simpa only [heq, center_touches] using h₁ (q.side + 5)
  · exact ht
  · apply (unseen ht).elim
    simpa only [← heq, center_touches] using h₂ (p.side + 5)

private def shellCount (r : ℕ) : ℕ := 1 + 3 * r * (r + 1)

/-- The number of complete cells at a vertex that closes a cell. -/
private def rank (p : Phase) : ℕ :=
  shellCount (p.ring - 1) + p.side.val * p.ring + p.offset

private lemma shellCount_step (r : ℕ) : shellCount (r + 1) = shellCount r + 6 * (r + 1) := by
  dsimp [shellCount]
  ring

private lemma shellCount_mono : Monotone shellCount := by
  intro p q hp
  unfold shellCount
  gcongr

private lemma rank_pos (p : Phase) : 1 ≤ rank p := by
  unfold rank shellCount
  omega

private lemma rank_upper (p : Phase) : rank p ≤ shellCount p.ring := by
  have hj := p.bound
  have hk := p.side.isLt
  have hm := Nat.mul_le_mul_right p.ring (show p.side.val ≤ 5 by omega)
  cases hr : p.ring with
  | zero => simp [rank,hr, show p.offset = 0 by omega]
  | succ r =>
    rw [hr] at hm hj
    simp only [rank,hr,Nat.succ_sub_one,shellCount_step]
    omega

private lemma rank_after_shell {p : Phase} (h : Eligible p) {r : ℕ} (hr : r < p.ring) :
    shellCount r < rank p := by
  have hmul : 0 < p.side.val * p.ring + p.offset := by
    rcases h.2.1 with hk | hj
    · have hk' : 0 < p.side.val := by
        by_contra hh
        apply hk
        exact Fin.ext (by change p.side.val = 0; omega)
      have hm := Nat.mul_pos hk' (show 0 < p.ring by omega)
      omega
    · omega
  unfold rank
  have hb := shellCount_mono (show r ≤ p.ring - 1 by omega)
  omega

private lemma rank_lt_of_time_lt {p q : Phase} (hp : Eligible p) (hq : Eligible q)
    (ht : time p < time q) :
    rank p < rank q := by
  rcases lt_trichotomy p.ring q.ring with hlt | hr | hgt
  · exact (rank_upper p).trans_lt (rank_after_shell hq hlt)
  · rcases lt_trichotomy p.side.val q.side.val with hlt | hk | hgt
    · have hpj : p.offset < p.ring := by
        rcases hp.2.2 with h | he
        · exact h
        · have hmax := q.side.isLt
          rw [he] at hlt
          change 5 < q.side.val at hlt
          omega
      have hm := Nat.mul_le_mul_right p.ring (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hm
      unfold rank
      rw [← hr]
      omega
    · have hside := Fin.ext hk
      simp only [time, hp.1, hq.1, Bool.toNat_false, Nat.add_zero] at ht
      rw [← hr, ← hside] at ht
      unfold rank
      rw [← hr, ← hside]
      omega
    · exact ((time_lt_side hr.symm hgt).not_gt ht).elim
  · exact ((time_lt_ring hgt).not_gt ht).elim

private lemma rank_inj : Set.InjOn rank {p | Eligible p} := by
  intro p hp q hq h
  apply time_injective
  rcases lt_trichotomy (time p) (time q) with h₁ | he | h₂
  · exact ((rank_lt_of_time_lt hp hq h₁).ne h).elim
  · exact he
  · exact ((rank_lt_of_time_lt hq hp h₂).ne h.symm).elim

private lemma phase_of_rank (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : Phase, Eligible p ∧ rank p = n := by
  have hx : ∃ r : ℕ, n ≤ shellCount r := by
    use n
    unfold shellCount
    have hmul : n * 1 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    nlinarith
  let r := Nat.find hx
  have hu : n ≤ shellCount r := Nat.find_spec hx
  have hmin (s : ℕ) (hs : s < r) : shellCount s < n := Nat.lt_of_not_ge (Nat.find_min hx hs)
  by_cases hr : r = 0
  · have h1 : n = 1 := by simpa [hr, shellCount, Nat.le_antisymm_iff, hn] using hu
    subst n
    exact ⟨bp 0 5 0 le_rfl,by simp [Eligible,bp],rfl⟩
  have hl := hmin (r - 1) (by omega)
  have he : shellCount r = shellCount (r - 1) + 6 * r := by
    have hs : r - 1 + 1 = r := by omega
    simpa only [hs] using shellCount_step (r - 1)
  let d := n - shellCount (r - 1)
  have hd : shellCount (r - 1) + d = n := by dsimp [d]; omega
  have hp : 0 < d := by dsimp [d]; omega
  have hd6 : d ≤ 6 * r := by omega
  by_cases h6 : d = 6 * r
  · refine ⟨bp r 5 r le_rfl, ⟨rfl,Or.inl (by change (5 : Fin 6) ≠ 0; decide),Or.inr rfl⟩, ?_⟩
    simp [rank,bp]
    omega
  · have hk : d / r < 6 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hj : d % r < r := Nat.mod_lt _ (by omega)
    have hh := Nat.mod_add_div d r
    let k : Fin 6 := ⟨d / r, hk⟩
    refine ⟨bp r k (d % r) hj.le, ⟨rfl, ?_, Or.inl hj⟩, ?_⟩
    · change k ≠ 0 ∨ d % r ≠ 0
      by_contra! h
      have heq := congrArg Fin.val h.1
      change d / r = 0 at heq
      rw [heq,h.2,mul_zero,add_zero] at hh
      omega
    · change shellCount (r - 1) + (d / r) * r + d % r = n
      rw [Nat.mul_comm (d / r) r]
      omega

private def finished (t : ℕ) : Set Phase := {p | Eligible p ∧ time p ≤ t}

private lemma cells_eq_finished (t : ℕ) : cells t = (finished t).ncard := by
  have h : Set.BijOn center (finished t) {c | Closed t c} := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact (closed_iff t (center p)).2 ⟨p,hp.1,hp.2,rfl⟩
    · intro p hp q hq he
      exact center_inj hp.1 hq.1 he
    · intro c hc
      obtain ⟨p,hp,ht,he⟩ := (closed_iff t c).1 hc
      exact ⟨p,⟨hp,ht⟩,he⟩
  unfold cells
  have hset : {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2} = {c | Closed t c} := by
    ext c
    simp only [Set.mem_ofPred_eq, Closed, seen_iff]
  rw [hset, ← h.ncard_eq]

private lemma cells_at_event (p : Phase) (hp : Eligible p) : cells (time p) = rank p := by
  have h : Set.BijOn rank (finished (time p)) (Set.Icc 1 (rank p)) := by
    refine ⟨?_,?_,?_⟩
    · intro q hq
      refine ⟨rank_pos _, ?_⟩
      rcases lt_or_eq_of_le hq.2 with ht | ht
      · exact (rank_lt_of_time_lt hq.1 hp ht).le
      · rw [time_injective ht]
    · intro q hq r hr he
      exact rank_inj hq.1 hr.1 he
    · intro n hn
      obtain ⟨q,hq,hr⟩ := phase_of_rank n hn.1
      refine ⟨q,⟨hq,?_⟩,hr⟩
      by_contra! ht
      have hh := rank_lt_of_time_lt hp hq ht
      exact hh.not_ge (hr ▸ hn.2)
  rw [cells_eq_finished, h.ncard_eq, Set.ncard_Icc_nat]
  omega

private lemma cells_before_event {p : Phase} (hp : Eligible p) {t : ℕ} (ht : t < time p) :
    cells t < rank p := by
  rw [cells_eq_finished]
  have hle := Set.ncard_le_ncard_of_injOn (s := finished t) (t := Set.Icc 1 (rank p - 1))
    rank (fun q hq => ⟨rank_pos _, by
      have h := rank_lt_of_time_lt hq.1 hp (hq.2.trans_lt ht)
      omega⟩) (fun _ hq _ hr he => rank_inj hq.1 hr.1 he) (Set.finite_Icc _ _)
  rw [Set.ncard_Icc_nat] at hle
  have := rank_pos p
  omega

private lemma a_at_event {p : Phase} (hp : Eligible p) : a (rank p) = time p := by
  unfold a
  have h : time p ∈ {t : ℕ | rank p ≤ cells t} := by
    change rank p ≤ cells (time p)
    rw [cells_at_event _ hp]
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨_,h⟩ ?_)
  intro t ht
  by_contra! hlt
  exact (cells_before_event hp hlt).not_ge ht

private lemma event_formula (p : Phase) (hp : Eligible p) :
    (time p : ℤ) = 2 * (rank p : ℤ) + ⌈Real.sqrt (12 * (rank p : ℝ) - 3)⌉ := by
  rcases p with ⟨r,k,j,b,hj,hb⟩
  have hfalse : b = false := hp.1
  subst b
  let p := bp r k j hj
  change (time p : ℤ) = 2 * (rank p : ℤ) + ⌈Real.sqrt (12 * (rank p : ℝ) - 3)⌉
  by_cases hr : r = 0
  · subst r
    have hz : j = 0 := by omega
    subst j
    have hk : k = 5 := by simpa [Eligible] using hp.2.2
    subst k
    have hs : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [p,time,start,rank,shellCount,bp,hs]
  let d : ℤ := 6 * (r : ℤ) + (k.val : ℤ) - 2
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hc : shellCount (r - 1) = 1 + 3 * (r - 1) * r := by
    unfold shellCount
    rw [show r - 1 + 1 = r by omega]
  have hn : (rank p : ℤ) = 1 + 3 * ((r : ℤ) - 1) * r + (k.val : ℤ) * r + j := by
    simp [rank,p,bp,hc,Nat.cast_sub (by omega : 1 ≤ r)]
  have ht : (time p : ℤ) = 6 * (r : ℤ)^2 + (k.val : ℤ) * (2 * (r : ℤ) + 1) + 2 * (j : ℤ) := by
    simp [time,start,p,bp]
  have hlo : (d - 1)^2 < 12 * (rank p : ℤ) - 3 := by
    rw [hn]
    dsimp [d]
    have hnonzero : k ≠ 0 ∨ j ≠ 0 := hp.2.1
    fin_cases k <;> norm_num at hnonzero ⊢
    · have hjp : (0 : ℤ) < j := by omega
      nlinarith
    all_goals nlinarith
  have hhi : 12 * (rank p : ℤ) - 3 ≤ d^2 := by
    rw [hn]
    dsimp [d]
    by_cases hlt : j < r
    · have hj' : (j : ℤ) ≤ (r : ℤ) - 1 := by omega
      fin_cases k <;> norm_num <;> nlinarith
    · have hk : k = 5 := hp.2.2.resolve_left hlt
      have hEq : j = r := by omega
      rw [hk,hEq]
      norm_num
      ring_nf
      omega
  have hz : ⌈Real.sqrt (12 * (rank p : ℝ) - 3)⌉ = d := by
    rw [Int.ceil_eq_iff]
    constructor
    · apply Real.lt_sqrt_of_sq_lt
      exact_mod_cast hlo
    · apply (Real.sqrt_le_iff).2
      exact ⟨by exact_mod_cast hd, by exact_mod_cast hhi⟩
  rw [hz,ht,hn]
  dsimp [d]
  ring

private theorem formula : ∀ n : ℕ, 0 < n → (a n : ℤ) = 2 * n + ⌈Real.sqrt (12 * n - 3)⌉ := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := phase_of_rank n hn
  rw [a_at_event hp]
  exact event_formula p hp

end A182617


theorem OMA.solution : type_of% @OMA.S_oeis_a182617.main := by
  exact A182617.formula

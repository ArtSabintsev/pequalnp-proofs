import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1857_aux

private def adjG {h m : Nat} (src dst : Fin m → Fin (h + 1)) (x y : Fin (h + 1)) : Prop :=
  ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)

private def properG {h m : Nat} (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) : Prop :=
  ∀ e, f (src e) ≠ f (dst e)

private def circG {h m : Nat} (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int) : Prop :=
  ∀ x : Fin (h + 1),
    (∑ e : Fin m, if src e = x then z e else 0) =
      ∑ e : Fin m, if dst e = x then z e else 0

private def stepG {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f : Fin (h + 1) → Fin 3) (e : Fin m) : Int :=
  if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1

private def divFlow {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (z : Fin m → Int) (w : Fin (h + 1)) : Int :=
  (∑ e : Fin m, if src e = w then z e else 0) -
    ∑ e : Fin m, if dst e = w then z e else 0

private lemma circG_iff_divFlow {h m : Nat} (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int) :
    circG src dst z ↔ ∀ w, divFlow src dst z w = 0 := by
  constructor
  · intro hz w
    unfold divFlow
    rw [hz w, sub_self]
  · intro hz w
    have h0 := hz w
    unfold divFlow at h0
    omega

private lemma divFlow_zero {h m : Nat} (src dst : Fin m → Fin (h + 1)) (w : Fin (h + 1)) :
    divFlow src dst (fun _ => 0) w = 0 := by
  simp [divFlow]

private lemma divFlow_add {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (z1 z2 : Fin m → Int) (w : Fin (h + 1)) :
    divFlow src dst (fun e => z1 e + z2 e) w =
      divFlow src dst z1 w + divFlow src dst z2 w := by
  unfold divFlow
  have h1 : (∑ e : Fin m, if src e = w then z1 e + z2 e else 0) =
      (∑ e : Fin m, if src e = w then z1 e else 0) +
        ∑ e : Fin m, if src e = w then z2 e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  have h2 : (∑ e : Fin m, if dst e = w then z1 e + z2 e else 0) =
      (∑ e : Fin m, if dst e = w then z1 e else 0) +
        ∑ e : Fin m, if dst e = w then z2 e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  rw [h1, h2]
  omega

private lemma divFlow_sub {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (z1 z2 : Fin m → Int) (w : Fin (h + 1)) :
    divFlow src dst (fun e => z1 e - z2 e) w =
      divFlow src dst z1 w - divFlow src dst z2 w := by
  unfold divFlow
  have h1 : (∑ e : Fin m, if src e = w then z1 e - z2 e else 0) =
      (∑ e : Fin m, if src e = w then z1 e else 0) -
        ∑ e : Fin m, if src e = w then z2 e else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  have h2 : (∑ e : Fin m, if dst e = w then z1 e - z2 e else 0) =
      (∑ e : Fin m, if dst e = w then z1 e else 0) -
        ∑ e : Fin m, if dst e = w then z2 e else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  rw [h1, h2]
  omega

private lemma divFlow_unit {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (e0 : Fin m) (w : Fin (h + 1)) :
    divFlow src dst (fun e => if e = e0 then 1 else 0) w =
      (if src e0 = w then (1 : Int) else 0) - (if dst e0 = w then 1 else 0) := by
  unfold divFlow
  have h1 : (∑ e : Fin m, if src e = w then (if e = e0 then (1 : Int) else 0) else 0) =
      if src e0 = w then 1 else 0 := by
    have hrew : (∑ e : Fin m, if src e = w then (if e = e0 then (1 : Int) else 0) else 0) =
        ∑ e : Fin m, if e = e0 then (if src e0 = w then (1 : Int) else 0) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = e0
      · subst he; simp
      · simp [he]
    rw [hrew]
    simp
  have h2 : (∑ e : Fin m, if dst e = w then (if e = e0 then (1 : Int) else 0) else 0) =
      if dst e0 = w then 1 else 0 := by
    have hrew : (∑ e : Fin m, if dst e = w then (if e = e0 then (1 : Int) else 0) else 0) =
        ∑ e : Fin m, if e = e0 then (if dst e0 = w then (1 : Int) else 0) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = e0
      · subst he; simp
      · simp [he]
    rw [hrew]
    simp
  rw [h1, h2]

private lemma pathFlow_exists {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (x : Fin (h + 1)) (hx : Relation.ReflTransGen (adjG src dst) 0 x) :
    ∃ z : Fin m → Int, ∀ w : Fin (h + 1),
      divFlow src dst z w =
        (if (0 : Fin (h + 1)) = w then (1 : Int) else 0) - (if x = w then 1 else 0) := by
  induction hx with
  | refl =>
    refine ⟨fun _ => 0, fun w => ?_⟩
    rw [divFlow_zero]
    omega
  | @tail b c _ hbc ih =>
    rcases ih with ⟨z, hz⟩
    rcases hbc with ⟨e0, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
    · refine ⟨fun e => z e + if e = e0 then 1 else 0, fun w => ?_⟩
      rw [divFlow_add, hz w, divFlow_unit, hs, hd]
      omega
    · refine ⟨fun e => z e - if e = e0 then 1 else 0, fun w => ?_⟩
      rw [divFlow_sub, hz w, divFlow_unit, hs, hd]
      omega

private lemma potential_of_orth_circ {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x)
    (d : Fin m → Int)
    (horth : ∀ z : Fin m → Int, circG src dst z → (∑ e : Fin m, z e * d e) = 0) :
    ∃ φ : Fin (h + 1) → Int, ∀ e : Fin m, φ (dst e) - φ (src e) = d e := by
  have hpath : ∀ x : Fin (h + 1), ∃ z : Fin m → Int, ∀ w : Fin (h + 1),
      divFlow src dst z w =
        (if (0 : Fin (h + 1)) = w then (1 : Int) else 0) - (if x = w then 1 else 0) :=
    fun x => pathFlow_exists src dst x (hconn x)
  choose P hP using hpath
  refine ⟨fun x => ∑ e : Fin m, P x e * d e, fun e0 => ?_⟩
  let z : Fin m → Int := fun e => P (src e0) e + (if e = e0 then 1 else 0) - P (dst e0) e
  have hz : circG src dst z := by
    rw [circG_iff_divFlow]
    intro w
    change divFlow src dst (fun e => (P (src e0) e + if e = e0 then 1 else 0) - P (dst e0) e) w = 0
    rw [divFlow_sub, divFlow_add, hP (src e0) w, divFlow_unit, hP (dst e0) w]
    omega
  have h0 := horth z hz
  have hsum : (∑ e : Fin m, z e * d e) =
      (∑ e : Fin m, P (src e0) e * d e) + d e0 - ∑ e : Fin m, P (dst e0) e * d e := by
    have hsplit : (∑ e : Fin m, z e * d e) =
        ((∑ e : Fin m, P (src e0) e * d e) +
          ∑ e : Fin m, (if e = e0 then (1 : Int) else 0) * d e) -
          ∑ e : Fin m, P (dst e0) e * d e := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (P (src e0) e + (if e = e0 then 1 else 0) - P (dst e0) e) * d e = _
      ring
    rw [hsplit]
    have hunit : (∑ e : Fin m, (if e = e0 then (1 : Int) else 0) * d e) = d e0 := by
      have hrew : (∑ e : Fin m, (if e = e0 then (1 : Int) else 0) * d e) =
          ∑ e : Fin m, if e = e0 then d e0 else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e = e0
        · subst he; simp
        · simp [he]
      rw [hrew]
      simp
    rw [hunit]
  dsimp only
  omega

private lemma sum_mul_eval {h m : Nat} (idx : Fin m → Fin (h + 1))
    (z : Fin m → Int) (φ : Fin (h + 1) → Int) :
    (∑ e : Fin m, z e * φ (idx e)) =
      ∑ x : Fin (h + 1), (∑ e : Fin m, if idx e = x then z e else 0) * φ x := by
  have h1 : (∑ e : Fin m, z e * φ (idx e)) =
      ∑ e : Fin m, ∑ x : Fin (h + 1), if idx e = x then z e * φ x else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

private lemma orth_circ_of_potential {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (φ : Fin (h + 1) → Int) (d : Fin m → Int)
    (hφ : ∀ e : Fin m, φ (dst e) - φ (src e) = d e)
    (z : Fin m → Int) (hz : circG src dst z) :
    (∑ e : Fin m, z e * d e) = 0 := by
  have h1 : (∑ e : Fin m, z e * d e) =
      (∑ e : Fin m, z e * φ (dst e)) - ∑ e : Fin m, z e * φ (src e) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hφ e]
    ring
  rw [h1, sum_mul_eval dst z φ, sum_mul_eval src z φ]
  have h2 : (∑ x : Fin (h + 1), (∑ e : Fin m, if dst e = x then z e else 0) * φ x) =
      ∑ x : Fin (h + 1), (∑ e : Fin m, if src e = x then z e else 0) * φ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hz x]
  rw [h2, sub_self]

private lemma step_mod3 (a b : Fin 3) (hne : a ≠ b) :
    (((b.val : Int) - (a.val : Int)) -
      (if (a.val + 1) % 3 = b.val then (1 : Int) else -1)) % 3 = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

private def colorLift {h : Nat} (f0 : Fin (h + 1) → Fin 3) (H : Fin (h + 1) → Int)
    (x : Fin (h + 1)) : Fin 3 :=
  ⟨((((f0 x).val : Int) + H x) % 3).toNat, by
    have hnn := Int.emod_nonneg (((f0 x).val : Int) + H x) (by decide : (3 : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (((f0 x).val : Int) + H x) (by decide : (0 : Int) < 3)
    omega⟩

private lemma colorLift_val {h : Nat} (f0 : Fin (h + 1) → Fin 3) (H : Fin (h + 1) → Int)
    (x : Fin (h + 1)) :
    ((colorLift f0 H x).val : Int) = (((f0 x).val : Int) + H x) % 3 := by
  dsimp [colorLift]
  have hnn := Int.emod_nonneg (((f0 x).val : Int) + H x) (by decide : (3 : Int) ≠ 0)
  omega

private lemma colorLift_congr_at {h : Nat} (f0 : Fin (h + 1) → Fin 3)
    (H1 H2 : Fin (h + 1) → Int) (x : Fin (h + 1)) (heq : H1 x = H2 x) :
    colorLift f0 H1 x = colorLift f0 H2 x := by
  apply Fin.ext
  have h1 := colorLift_val f0 H1 x
  have h2 := colorLift_val f0 H2 x
  omega

private lemma colorLift_shift3 {h : Nat} (f0 : Fin (h + 1) → Fin 3) (H : Fin (h + 1) → Int)
    (q : Int) (x : Fin (h + 1)) :
    colorLift f0 (fun y => H y - 3 * q) x = colorLift f0 H x := by
  apply Fin.ext
  have hv1 := colorLift_val f0 (fun y => H y - 3 * q) x
  have hv2 := colorLift_val f0 H x
  omega

private lemma colorLift_add_one_ne {h : Nat} (f0 : Fin (h + 1) → Fin 3)
    (H1 H2 : Fin (h + 1) → Int) (x : Fin (h + 1)) (hstep : H2 x = H1 x + 1) :
    colorLift f0 H2 x ≠ colorLift f0 H1 x := by
  intro heq
  have hval : ((colorLift f0 H2 x).val : Int) = ((colorLift f0 H1 x).val : Int) :=
    congrArg (fun c : Fin 3 => (c.val : Int)) heq
  rw [colorLift_val, colorLift_val, hstep] at hval
  omega

private lemma colorLift_of_fin3 {h : Nat} (f0 : Fin (h + 1) → Fin 3) (H : Fin (h + 1) → Int)
    (x : Fin (h + 1)) (k : Fin 3) (hk : H x = (k.val : Int)) :
    colorLift f0 H x = f0 x + k := by
  apply Fin.ext
  have hv := colorLift_val f0 H x
  rw [hk] at hv
  have hadd : (f0 x + k).val = ((f0 x).val + k.val) % 3 := rfl
  omega

private lemma colorLift_edge_aux (a b : Fin 3) (hne : a ≠ b) (ha hb : Int)
    (h1 : (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = 1 → ha ≤ hb ∧ hb ≤ ha + 1)
    (h2 : (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) ≠ 1 → hb ≤ ha ∧ ha ≤ hb + 1) :
    let a' : Fin 3 := ⟨(((a.val : Int) + ha) % 3).toNat, by omega⟩
    let b' : Fin 3 := ⟨(((b.val : Int) + hb) % 3).toNat, by omega⟩
    a' ≠ b' ∧
      (if (a'.val + 1) % 3 = b'.val then (1 : Int) else -1) -
        (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = -2 * (hb - ha) := by
  dsimp only
  set a' : Fin 3 := ⟨(((a.val : Int) + ha) % 3).toNat, by omega⟩
  set b' : Fin 3 := ⟨(((b.val : Int) + hb) % 3).toNat, by omega⟩
  have ha' : (a'.val : Int) = ((a.val : Int) + ha) % 3 := by dsimp [a']; omega
  have hb' : (b'.val : Int) = ((b.val : Int) + hb) % 3 := by dsimp [b']; omega
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
  by_cases hcond : (a.val + 1) % 3 = b.val
  · simp only [hcond, ↓reduceIte] at h1 ⊢
    have hstep := h1 trivial
    refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
    split_ifs <;> omega
  · simp only [hcond, ↓reduceIte] at h2 ⊢
    have hstep := h2 (by decide)
    refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
    split_ifs <;> omega

private def validLift {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H : Fin (h + 1) → Int) : Prop :=
  (∀ e : Fin m,
    (stepG src dst f0 e = 1 → H (src e) ≤ H (dst e) ∧ H (dst e) ≤ H (src e) + 1) ∧
    (stepG src dst f0 e ≠ 1 → H (dst e) ≤ H (src e) ∧ H (src e) ≤ H (dst e) + 1)) ∧
  (∀ x : Fin (h + 1), A x (colorLift f0 H x) = true)

private def boundedLift {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H : Fin (h + 1) → Int) : Prop :=
  validLift src dst f0 A H ∧ ∀ x : Fin (h + 1), 0 ≤ H x ∧ H x ≤ 3

private lemma validLift_const {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hf0A : ∀ x, A x (f0 x) = true) (q : Int) :
    validLift src dst f0 A (fun _ => 3 * q) := by
  refine ⟨fun e => ⟨fun _ => ⟨le_rfl, by dsimp only; omega⟩, fun _ => ⟨le_rfl, by dsimp only; omega⟩⟩, fun x => ?_⟩
  have hcol : colorLift f0 (fun _ => 3 * q) x = f0 x := by
    apply Fin.ext
    have hv := colorLift_val f0 (fun _ => 3 * q) x
    have hlt := (f0 x).isLt
    omega
  rw [hcol]
  exact hf0A x

private lemma boundedLift_zero {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hf0A : ∀ x, A x (f0 x) = true) :
    boundedLift src dst f0 A (fun _ => 0) :=
  ⟨validLift_const src dst f0 A hf0A 0, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

private lemma boundedLift_three {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hf0A : ∀ x, A x (f0 x) = true) :
    boundedLift src dst f0 A (fun _ => 3) :=
  ⟨validLift_const src dst f0 A hf0A 1, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

private lemma validLift_shift3 {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H : Fin (h + 1) → Int) (hH : validLift src dst f0 A H) (q : Int) :
    validLift src dst f0 A (fun x => H x - 3 * q) := by
  refine ⟨fun e => ⟨fun hs => ?_, fun hs => ?_⟩, fun x => ?_⟩
  · have := (hH.1 e).1 hs; dsimp only; omega
  · have := (hH.1 e).2 hs; dsimp only; omega
  · rw [colorLift_shift3]
    exact hH.2 x

private lemma validLift_min {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H1 H2 : Fin (h + 1) → Int)
    (h1 : validLift src dst f0 A H1) (h2 : validLift src dst f0 A H2) :
    validLift src dst f0 A (fun x => min (H1 x) (H2 x)) := by
  refine ⟨fun e => ⟨fun hs => ?_, fun hs => ?_⟩, fun x => ?_⟩
  · have a1 := (h1.1 e).1 hs
    have a2 := (h2.1 e).1 hs
    dsimp only
    omega
  · have a1 := (h1.1 e).2 hs
    have a2 := (h2.1 e).2 hs
    dsimp only
    omega
  · by_cases hle : H1 x ≤ H2 x
    · rw [colorLift_congr_at f0 (fun y => min (H1 y) (H2 y)) H1 x (min_eq_left hle)]
      exact h1.2 x
    · rw [colorLift_congr_at f0 (fun y => min (H1 y) (H2 y)) H2 x (min_eq_right (le_of_not_ge hle))]
      exact h2.2 x

private lemma validLift_max {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H1 H2 : Fin (h + 1) → Int)
    (h1 : validLift src dst f0 A H1) (h2 : validLift src dst f0 A H2) :
    validLift src dst f0 A (fun x => max (H1 x) (H2 x)) := by
  refine ⟨fun e => ⟨fun hs => ?_, fun hs => ?_⟩, fun x => ?_⟩
  · have a1 := (h1.1 e).1 hs
    have a2 := (h2.1 e).1 hs
    dsimp only
    omega
  · have a1 := (h1.1 e).2 hs
    have a2 := (h2.1 e).2 hs
    dsimp only
    omega
  · by_cases hle : H1 x ≤ H2 x
    · rw [colorLift_congr_at f0 (fun y => max (H1 y) (H2 y)) H2 x (max_eq_right hle)]
      exact h2.2 x
    · rw [colorLift_congr_at f0 (fun y => max (H1 y) (H2 y)) H1 x (max_eq_left (le_of_not_ge hle))]
      exact h1.2 x

private lemma boundedLift_min {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H1 H2 : Fin (h + 1) → Int)
    (h1 : boundedLift src dst f0 A H1) (h2 : boundedLift src dst f0 A H2) :
    boundedLift src dst f0 A (fun x => min (H1 x) (H2 x)) :=
  ⟨validLift_min src dst f0 A H1 H2 h1.1 h2.1, fun x => by
    have b1 := h1.2 x; have b2 := h2.2 x; dsimp only; omega⟩

private lemma boundedLift_max {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (H1 H2 : Fin (h + 1) → Int)
    (h1 : boundedLift src dst f0 A H1) (h2 : boundedLift src dst f0 A H2) :
    boundedLift src dst f0 A (fun x => max (H1 x) (H2 x)) :=
  ⟨validLift_max src dst f0 A H1 H2 h1.1 h2.1, fun x => by
    have b1 := h1.2 x; have b2 := h2.2 x; dsimp only; omega⟩

private lemma validLift_coloring_props {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hf0p : properG src dst f0)
    (H : Fin (h + 1) → Int) (hH : validLift src dst f0 A H) :
    properG src dst (colorLift f0 H) ∧
      (∀ x, A x (colorLift f0 H x) = true) ∧
      ∀ z : Fin m → Int, circG src dst z →
        (∑ e : Fin m, z e * stepG src dst (colorLift f0 H) e) =
          ∑ e : Fin m, z e * stepG src dst f0 e := by
  have hedge : ∀ e : Fin m,
      colorLift f0 H (src e) ≠ colorLift f0 H (dst e) ∧
      stepG src dst (colorLift f0 H) e - stepG src dst f0 e =
        (-2 * H (dst e)) - (-2 * H (src e)) := by
    intro e
    have haux := colorLift_edge_aux (f0 (src e)) (f0 (dst e)) (hf0p e) (H (src e)) (H (dst e))
      (hH.1 e).1 (hH.1 e).2
    refine ⟨haux.1, ?_⟩
    have heq := haux.2
    change stepG src dst (colorLift f0 H) e - stepG src dst f0 e = _ at heq
    omega
  refine ⟨fun e => (hedge e).1, hH.2, fun z hz => ?_⟩
  have hzero := orth_circ_of_potential src dst (fun x => -2 * H x)
    (fun e => stepG src dst (colorLift f0 H) e - stepG src dst f0 e)
    (fun e => ((hedge e).2).symm) z hz
  have hsub : (∑ e : Fin m, z e * (stepG src dst (colorLift f0 H) e - stepG src dst f0 e)) =
      (∑ e : Fin m, z e * stepG src dst (colorLift f0 H) e) -
        ∑ e : Fin m, z e * stepG src dst f0 e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  omega

private lemma lift_of_coloring {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x)
    (f0 f : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hf0p : properG src dst f0) (hfp : properG src dst f)
    (hfA : ∀ x, A x (f x) = true)
    (hwind : ∀ z : Fin m → Int, circG src dst z →
      (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst f0 e) :
    ∃ H : Fin (h + 1) → Int, validLift src dst f0 A H ∧ ∀ x, colorLift f0 H x = f x := by
  have horth : ∀ z : Fin m → Int, circG src dst z →
      (∑ e : Fin m, z e * (stepG src dst f e - stepG src dst f0 e)) = 0 := by
    intro z hz
    have hsplit : (∑ e : Fin m, z e * (stepG src dst f e - stepG src dst f0 e)) =
        (∑ e : Fin m, z e * stepG src dst f e) - ∑ e : Fin m, z e * stepG src dst f0 e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hsplit, hwind z hz, sub_self]
  rcases potential_of_orth_circ src dst hconn
    (fun e => stepG src dst f e - stepG src dst f0 e) horth with ⟨φ, hφ⟩
  have hstep_vals : ∀ (col : Fin (h + 1) → Fin 3) (e : Fin m),
      stepG src dst col e = 1 ∨ stepG src dst col e = -1 := by
    intro col e
    unfold stepG
    split_ifs <;> simp
  have heven : ∀ x : Fin (h + 1), (φ x - φ 0) % 2 = 0 := by
    intro x
    have hx := hconn x
    induction hx with
    | refl => omega
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
      · have he := hφ e
        rw [hs, hd] at he
        rcases hstep_vals f e with hf1 | hf1 <;> rcases hstep_vals f0 e with hf01 | hf01 <;> omega
      · have he := hφ e
        rw [hs, hd] at he
        rcases hstep_vals f e with hf1 | hf1 <;> rcases hstep_vals f0 e with hf01 | hf01 <;> omega
  let ψ : Fin (h + 1) → Int := fun x => -(φ x - φ 0) / 2
  have hψ_mul : ∀ x : Fin (h + 1), -2 * ψ x = φ x - φ 0 := by
    intro x
    have he := heven x
    dsimp [ψ]
    omega
  have hψ_edge : ∀ e : Fin m, -2 * (ψ (dst e) - ψ (src e)) = stepG src dst f e - stepG src dst f0 e := by
    intro e
    have h1 := hψ_mul (dst e)
    have h2 := hψ_mul (src e)
    have h3 := hφ e
    omega
  have hmod : ∀ x : Fin (h + 1),
      (((f x).val : Int) - (f0 x).val - ψ x) % 3 = (((f 0).val : Int) - (f0 0).val - ψ 0) % 3 := by
    intro x
    have hx := hconn x
    induction hx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
      · have hm1 := step_mod3 (f (src e)) (f (dst e)) (hfp e)
        have hm2 := step_mod3 (f0 (src e)) (f0 (dst e)) (hf0p e)
        have he := hψ_edge e
        change (((f (dst e)).val : Int) - (f (src e)).val - stepG src dst f e) % 3 = 0 at hm1
        change (((f0 (dst e)).val : Int) - (f0 (src e)).val - stepG src dst f0 e) % 3 = 0 at hm2
        rw [hs, hd] at hm1 hm2 he
        omega
      · have hm1 := step_mod3 (f (src e)) (f (dst e)) (hfp e)
        have hm2 := step_mod3 (f0 (src e)) (f0 (dst e)) (hf0p e)
        have he := hψ_edge e
        change (((f (dst e)).val : Int) - (f (src e)).val - stepG src dst f e) % 3 = 0 at hm1
        change (((f0 (dst e)).val : Int) - (f0 (src e)).val - stepG src dst f0 e) % 3 = 0 at hm2
        rw [hs, hd] at hm1 hm2 he
        omega
  let c0 : Int := ((f 0).val : Int) - (f0 0).val - ψ 0
  let H : Fin (h + 1) → Int := fun x => ψ x + c0
  have hcol : ∀ x : Fin (h + 1), colorLift f0 H x = f x := by
    intro x
    apply Fin.ext
    have hv := colorLift_val f0 H x
    have hHx : H x = ψ x + c0 := rfl
    rw [hHx] at hv
    have hm := hmod x
    have hlt := (f x).isLt
    have hc0 : c0 = ((f 0).val : Int) - (f0 0).val - ψ 0 := rfl
    rw [hc0] at hv
    omega
  refine ⟨H, ⟨fun e => ⟨fun hs => ?_, fun hs => ?_⟩, fun x => ?_⟩, hcol⟩
  · have he := hψ_edge e
    rcases hstep_vals f e with hf1 | hf1
    · dsimp [H]; omega
    · dsimp [H]; omega
  · have he := hψ_edge e
    have hs0 : stepG src dst f0 e = -1 := (hstep_vals f0 e).resolve_left hs
    rcases hstep_vals f e with hf1 | hf1
    · dsimp [H]; omega
    · dsimp [H]; omega
  · rw [hcol x]
    exact hfA x

private lemma reach_height {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (u v : Fin (h + 1)) (f0 : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (σ : Equiv.Perm (Fin 3))
    (hsigma : ∀ H, boundedLift src dst f0 A H → colorLift f0 H v = σ (colorLift f0 H u))
    (hattU : ∀ k : Int, 0 ≤ k → k ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K u = k)
    (hattV : ∀ k : Int, 0 ≤ k → k ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K v = k)
    (htop : boundedLift src dst f0 A (fun _ => 3)) :
    ∀ (n : Nat) (H : Fin (h + 1) → Int),
      boundedLift src dst f0 A H →
      H u = H v →
      (∑ x : Fin (h + 1), (3 - H x)).toNat ≤ n →
      ∀ k : Int, H u ≤ k → k ≤ 3 →
        ∃ K, boundedLift src dst f0 A K ∧ K u = k ∧ K v = k := by
  intro n
  induction n with
  | zero =>
    intro H hH hHuv hrem k hle hk3
    have hnonneg : ∀ x : Fin (h + 1), 0 ≤ 3 - H x := fun x => by have := hH.2 x; omega
    have hsum0 : (∑ x : Fin (h + 1), (3 - H x)) = 0 := by
      have hge : 0 ≤ ∑ x : Fin (h + 1), (3 - H x) := Finset.sum_nonneg fun x _ => hnonneg x
      omega
    have hHu3 : H u = 3 := by
      have hle_sum : 3 - H u ≤ ∑ x : Fin (h + 1), (3 - H x) :=
        Finset.single_le_sum (f := fun x => 3 - H x) (fun x _ => hnonneg x) (Finset.mem_univ u)
      have hbu := hH.2 u
      omega
    have hk : k = H u := by omega
    exact ⟨H, hH, hk.symm, by omega⟩
  | succ n ih =>
    intro H hH hHuv hrem k hle hk3
    by_cases hkeq : k = H u
    · exact ⟨H, hH, hkeq.symm, by omega⟩
    · have hHult : H u < k := by omega
      have hHu3 : H u < 3 := by omega
      let P : Nat → Prop := fun s =>
        ∃ M : Fin (h + 1) → Int,
          boundedLift src dst f0 A M ∧
          (∀ x, H x ≤ M x) ∧
          (∃ x, H x < M x) ∧
          (∑ x : Fin (h + 1), M x).toNat = s
      have hexP : ∃ s, P s := by
        refine ⟨(∑ _x : Fin (h + 1), (3 : Int)).toNat, fun _ => 3, htop,
          fun x => (hH.2 x).2, ⟨u, hHu3⟩, rfl⟩
      classical
      let s0 := Nat.find hexP
      have hs0 : P s0 := Nat.find_spec hexP
      rcases hs0 with ⟨H', hH', hle', hlt', hsum'⟩
      have hno_between : ∀ M : Fin (h + 1) → Int,
          boundedLift src dst f0 A M →
          (∀ x, H x ≤ M x) → (∃ x, H x < M x) →
          (∀ x, M x ≤ H' x) → (∃ x, M x < H' x) → False := by
        intro M hM hHM hHMlt hMH' hMH'lt
        have hsum_lt : (∑ x : Fin (h + 1), M x) < ∑ x : Fin (h + 1), H' x := by
          rcases hMH'lt with ⟨x0, hx0⟩
          exact Finset.sum_lt_sum (fun x _ => hMH' x) ⟨x0, Finset.mem_univ x0, hx0⟩
        have hM_nn : 0 ≤ ∑ x : Fin (h + 1), M x :=
          Finset.sum_nonneg fun x _ => (hM.2 x).1
        have hnat_lt : (∑ x : Fin (h + 1), M x).toNat < s0 := by omega
        exact Nat.find_min hexP hnat_lt ⟨M, hM, hHM, hHMlt, rfl⟩
      have hstep_coord : ∀ w : Fin (h + 1),
          (∀ m : Int, 0 ≤ m → m ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K w = m) →
          H' w ≤ H w + 1 := by
        intro w hatt
        by_contra hbig
        have hmid_ge : 0 ≤ H w + 1 := by have := hH.2 w; omega
        have hmid_le : H w + 1 ≤ 3 := by have := hH'.2 w; omega
        rcases hatt (H w + 1) hmid_ge hmid_le with ⟨K0, hK0, hK0w⟩
        let M : Fin (h + 1) → Int := fun x => max (H x) (min (H' x) (K0 x))
        have hM_bdd : boundedLift src dst f0 A M :=
          boundedLift_max src dst f0 A H (fun x => min (H' x) (K0 x)) hH
            (boundedLift_min src dst f0 A H' K0 hH' hK0)
        have hMw : M w = H w + 1 := by
          dsimp [M]
          rw [hK0w]
          omega
        exact hno_between M hM_bdd
          (fun x => le_max_left _ _)
          ⟨w, by omega⟩
          (fun x => max_le (hle' x) (min_le_left _ _))
          ⟨w, by omega⟩
      have hstepU : H' u ≤ H u + 1 := hstep_coord u hattU
      have hstepV : H' v ≤ H v + 1 := hstep_coord v hattV
      have hU_cases : H' u = H u ∨ H' u = H u + 1 := by have := hle' u; omega
      have hV_cases : H' v = H v ∨ H' v = H v + 1 := by have := hle' v; omega
      have hsigH := hsigma H hH
      have hsigH' := hsigma H' hH'
      have hH'uv : H' u = H' v := by
        rcases hU_cases with hu0 | hu1 <;> rcases hV_cases with hv0 | hv1
        · omega
        · exfalso
          have hcolU : colorLift f0 H' u = colorLift f0 H u := colorLift_congr_at f0 H' H u hu0
          have hcolV : colorLift f0 H' v = colorLift f0 H v := by
            rw [hsigH', hcolU, ← hsigH]
          exact colorLift_add_one_ne f0 H H' v hv1 hcolV
        · exfalso
          have hcolV : colorLift f0 H' v = colorLift f0 H v := colorLift_congr_at f0 H' H v hv0
          have hcolU : colorLift f0 H' u = colorLift f0 H u := by
            apply σ.injective
            rw [← hsigH', ← hsigH, hcolV]
          exact colorLift_add_one_ne f0 H H' u hu1 hcolU
        · omega
      have hrem' : (∑ x : Fin (h + 1), (3 - H' x)).toNat ≤ n := by
        have hlt_sum : (∑ x : Fin (h + 1), (3 - H' x)) < ∑ x : Fin (h + 1), (3 - H x) := by
          rcases hlt' with ⟨x0, hx0⟩
          exact Finset.sum_lt_sum (fun x _ => by have := hle' x; omega)
            ⟨x0, Finset.mem_univ x0, by omega⟩
        have hnn' : 0 ≤ ∑ x : Fin (h + 1), (3 - H' x) :=
          Finset.sum_nonneg fun x _ => by have := hH'.2 x; omega
        omega
      exact ih H' hH' hH'uv hrem' k (by omega) hk3

private lemma necessity (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (h m : Nat) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
    (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x)
    (hchar : ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
      ∃ f : Fin (h + 1) → Fin 3,
        properG src dst f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
        ∀ z : Fin m → Int, circG src dst z →
          (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst g e) :
    S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a + c := by
  by_cases hcard : S.card ≤ 2
  · exact Or.inl hcard
  · right
    have hS_all : ∀ a : Fin 3, a ∈ S := by
      intro a
      by_contra ha
      have hsub : S ⊆ Finset.univ.erase a := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), Finset.mem_univ x⟩
      have hle : S.card ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
      have herase : (Finset.univ.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    rcases (hchar 0 (σ 0)).mp ⟨hS_all 0, rfl⟩ with ⟨f0, hf0p, hf0A, _, _, hf0w⟩
    have hsigma : ∀ H, boundedLift src dst f0 A H → colorLift f0 H v = σ (colorLift f0 H u) := by
      intro H hH
      rcases validLift_coloring_props src dst f0 A hf0p H hH.1 with ⟨hp, hA, hw⟩
      have hw_g : ∀ z : Fin m → Int, circG src dst z →
          (∑ e : Fin m, z e * stepG src dst (colorLift f0 H) e) =
            ∑ e : Fin m, z e * stepG src dst g e := by
        intro z hz
        rw [hw z hz, hf0w z hz]
      exact ((hchar (colorLift f0 H u) (colorLift f0 H v)).mpr
        ⟨colorLift f0 H, hp, hA, rfl, rfl, hw_g⟩).2
    have hbot : boundedLift src dst f0 A (fun _ => 0) := boundedLift_zero src dst f0 A hf0A
    have htop : boundedLift src dst f0 A (fun _ => 3) := boundedLift_three src dst f0 A hf0A
    have hatt_of_col : ∀ (w : Fin (h + 1)),
        (∀ t : Fin 3, ∃ f : Fin (h + 1) → Fin 3,
          properG src dst f ∧ (∀ x, A x (f x) = true) ∧ f w = t ∧
          ∀ z : Fin m → Int, circG src dst z →
            (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst f0 e) →
        ∀ k : Int, 0 ≤ k → k ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K w = k := by
      intro w hcolw k hk0 hk3
      by_cases hk0' : k = 0
      · exact ⟨fun _ => 0, hbot, hk0'.symm⟩
      · by_cases hk3' : k = 3
        · exact ⟨fun _ => 3, htop, hk3'.symm⟩
        · have hklt : k.toNat < 3 := by omega
          let t : Fin 3 := f0 w + ⟨k.toNat, hklt⟩
          rcases hcolw t with ⟨f, hfp, hfA, hfw, hfw0⟩
          rcases lift_of_coloring src dst hconn f0 f A hf0p hfp hfA hfw0 with ⟨H, hHv, hHc⟩
          let q : Int := H w / 3
          let H' : Fin (h + 1) → Int := fun x => H x - 3 * q
          have hH'v : validLift src dst f0 A H' := validLift_shift3 src dst f0 A H hHv q
          have hH'w_eq : H' w = k := by
            have hcol_eq : colorLift f0 H' w = t := by
              rw [colorLift_shift3, hHc w, hfw]
            have hval := congrArg (fun c : Fin 3 => (c.val : Int)) hcol_eq
            rw [colorLift_val] at hval
            have htval_nat : t.val = ((f0 w).val + k.toNat) % 3 := rfl
            have htval : (t.val : Int) = (((f0 w).val : Int) + k) % 3 := by omega
            have hdiv : 0 ≤ H' w ∧ H' w < 3 := by
              dsimp [H', q]
              omega
            omega
          let K : Fin (h + 1) → Int := fun x => min 3 (max 0 (H' x))
          have hKv : validLift src dst f0 A K :=
            validLift_min src dst f0 A (fun _ => 3) (fun x => max 0 (H' x)) htop.1
              (validLift_max src dst f0 A (fun _ => 0) H' hbot.1 hH'v)
          have hKb : boundedLift src dst f0 A K :=
            ⟨hKv, fun x => by dsimp [K]; omega⟩
          refine ⟨K, hKb, ?_⟩
          dsimp [K]
          rw [hH'w_eq]
          omega
    have hattU : ∀ k : Int, 0 ≤ k → k ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K u = k := by
      refine hatt_of_col u (fun t => ?_)
      rcases (hchar t (σ t)).mp ⟨hS_all t, rfl⟩ with ⟨f, hfp, hfA, hfu, _, hfwg⟩
      exact ⟨f, hfp, hfA, hfu, fun z hz => by rw [hfwg z hz, hf0w z hz]⟩
    have hattV : ∀ k : Int, 0 ≤ k → k ≤ 3 → ∃ K, boundedLift src dst f0 A K ∧ K v = k := by
      refine hatt_of_col v (fun t => ?_)
      rcases (hchar (σ.symm t) t).mp ⟨hS_all (σ.symm t), (σ.apply_symm_apply t).symm⟩ with
        ⟨f, hfp, hfA, _, hfv, hfwg⟩
      exact ⟨f, hfp, hfA, hfv, fun z hz => by rw [hfwg z hz, hf0w z hz]⟩
    refine ⟨f0 v - f0 u, fun a => ?_⟩
    let d : Fin 3 := a - f0 u
    rcases reach_height src dst u v f0 A σ hsigma hattU hattV htop
      (∑ x : Fin (h + 1), (3 - (0 : Int))).toNat (fun _ => 0) hbot rfl le_rfl
      (d.val : Int) (by omega) (by have := d.isLt; omega) with ⟨K, hK, hKu, hKv⟩
    have hsigK := hsigma K hK
    have hcolU : colorLift f0 K u = a := by
      rw [colorLift_of_fin3 f0 K u d hKu]
      dsimp [d]
      abel
    have hcolV : colorLift f0 K v = a + (f0 v - f0 u) := by
      rw [colorLift_of_fin3 f0 K v d hKv]
      dsimp [d]
      abel
    rw [hcolU, hcolV] at hsigK
    exact hsigK.symm

private lemma fin3_perm_dichotomy (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (h : S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a + c) :
    (∃ c : Fin 3, ∀ a ∈ S, σ a = a + c) ∨
    (∃ a0 a1 c : Fin 3, a0 ≠ a1 ∧ (∀ x : Fin 3, x ∈ S ↔ x = a0 ∨ x = a1) ∧
      σ a0 = a1 + c ∧ σ a1 = a0 + c) := by
  rcases h with hcard | ⟨c, hc⟩
  · by_cases hne : S.Nonempty
    · rcases hne with ⟨a0, ha0⟩
      by_cases hne2 : (S.erase a0).Nonempty
      · rcases hne2 with ⟨a1, ha1⟩
        have h1ne0 : a1 ≠ a0 := (Finset.mem_erase.mp ha1).1
        have ha1S : a1 ∈ S := (Finset.mem_erase.mp ha1).2
        have hSmem : ∀ x : Fin 3, x ∈ S ↔ x = a0 ∨ x = a1 := by
          intro x
          constructor
          · intro hx
            by_contra hnot
            push Not at hnot
            have hsub : ({a0, a1, x} : Finset (Fin 3)) ⊆ S := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have h3 : ({a0, a1, x} : Finset (Fin 3)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Ne.symm hnot.2]
              · simp [Ne.symm h1ne0, Ne.symm hnot.1]
            have hle := Finset.card_le_card hsub
            omega
          · rintro (rfl | rfl) <;> assumption
        have hne_d : a1 - a0 ≠ 0 := sub_ne_zero.mpr h1ne0
        have hne_e : σ a1 - σ a0 ≠ 0 := sub_ne_zero.mpr (fun heq => h1ne0 (σ.injective heq))
        have hde : σ a1 - σ a0 = a1 - a0 ∨ σ a1 - σ a0 = -(a1 - a0) := by
          generalize a1 - a0 = d at hne_d ⊢
          generalize σ a1 - σ a0 = e at hne_e ⊢
          fin_cases d <;> fin_cases e <;> simp_all <;> decide
        rcases hde with hsame | hflip
        · left
          refine ⟨σ a0 - a0, fun a ha => ?_⟩
          rcases (hSmem a).mp ha with haeq | haeq
          · rw [haeq]; abel
          · rw [haeq]
            have : σ a1 = σ a0 + (a1 - a0) := by
              calc σ a1 = σ a0 + (σ a1 - σ a0) := by abel
              _ = σ a0 + (a1 - a0) := by rw [hsame]
            rw [this]
            abel
        · right
          refine ⟨a0, a1, σ a0 - a1, Ne.symm h1ne0, hSmem, by abel, ?_⟩
          have : σ a1 = σ a0 + -(a1 - a0) := by
            calc σ a1 = σ a0 + (σ a1 - σ a0) := by abel
            _ = σ a0 + -(a1 - a0) := by rw [hflip]
          rw [this]
          abel
      · left
        refine ⟨σ a0 - a0, fun a ha => ?_⟩
        have haeq : a = a0 := by
          by_contra hne_a
          exact hne2 ⟨a, Finset.mem_erase.mpr ⟨hne_a, ha⟩⟩
        subst haeq
        abel
    · left
      refine ⟨0, fun a ha => False.elim (hne ⟨a, ha⟩)⟩
  · exact Or.inl ⟨c, fun a _ => hc a⟩

private lemma fin3_step_one_iff (a b : Fin 3) :
    ((a.val + 1) % 3 = b.val) ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma stepG_eq_one_imp {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f : Fin (h + 1) → Fin 3) (e : Fin m) (hs : stepG src dst f e = 1) :
    f (dst e) = f (src e) + 1 := by
  rw [← fin3_step_one_iff]
  unfold stepG at hs
  by_contra hne
  simp only [hne, ↓reduceIte] at hs
  omega

private lemma fin3_ne_add_one (x : Fin 3) : x ≠ x + 1 := by
  fin_cases x <;> decide

private lemma fin3_add_one_ne_add_two (x : Fin 3) : x + 1 ≠ x + 2 := by
  fin_cases x <;> decide

private lemma fin3_add_two_ne_self (x : Fin 3) : x + 2 ≠ x := by
  fin_cases x <;> decide

private lemma fin3_add_two_add_one (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> decide

private lemma gadget_translation (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (c : Fin 3) (hσ : ∀ a ∈ S, σ a = a + c) :
    ∃ (h m : Nat) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
      (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x) ∧
      properG src dst g ∧
      ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
        ∃ f : Fin (h + 1) → Fin 3,
          properG src dst f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
          ∀ z : Fin m → Int, circG src dst z →
            (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst g e := by
  let src : Fin 3 → Fin 3 := fun e => e
  let dst : Fin 3 → Fin 3 := fun e => e + 1
  let g : Fin 3 → Fin 3 := fun x => x
  let A : Fin 3 → Fin 3 → Bool := fun x y => if x = 0 then decide (y ∈ S) else true
  refine ⟨2, 3, src, dst, 0, c, g, A, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩).tail ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · intro e
    fin_cases e <;> decide
  · intro a b
    have hg_step : ∀ e : Fin 3, stepG src dst g e = 1 := by
      intro e; fin_cases e <;> decide
    constructor
    · rintro ⟨haS, rfl⟩
      let f : Fin 3 → Fin 3 := fun x => a + x
      have hf_step : ∀ e : Fin 3, stepG src dst f e = 1 := by
        intro e
        unfold stepG
        have h1 : ((f (src e)).val + 1) % 3 = (f (dst e)).val := by
          rw [fin3_step_one_iff]
          dsimp [f, src, dst]
          abel
        simp [h1]
      refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        dsimp [f, src, dst]
        fin_cases a <;> fin_cases e <;> decide
      · intro x
        fin_cases x
        · simp [A, f, haS]
        · simp [A]
        · simp [A]
      · simp [f]
      · rw [hσ a haS]
      · intro z _
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hf_step e, hg_step e]
    · rintro ⟨f, _, hA, hfu, hfv, hwind⟩
      have haS : a ∈ S := by
        have h0 := hA 0
        rw [hfu] at h0
        simpa [A] using h0
      have hz1 : circG src dst (fun _ => 1) := by
        intro x
        fin_cases x <;> decide
      have hw := hwind (fun _ => 1) hz1
      have hsum_g : (∑ e : Fin 3, (1 : Int) * stepG src dst g e) = 3 := by
        simp [hg_step]
      rw [hsum_g] at hw
      have hsum_f : (∑ e : Fin 3, (1 : Int) * stepG src dst f e) =
          stepG src dst f 0 + stepG src dst f 1 + stepG src dst f 2 := by
        simp [Fin.sum_univ_three]
      rw [hsum_f] at hw
      have hle : ∀ e : Fin 3, stepG src dst f e ≤ 1 := by
        intro e; unfold stepG; split_ifs <;> omega
      have hs0 : stepG src dst f 0 = 1 := by
        have := hle 0; have := hle 1; have := hle 2; omega
      have hs1 : stepG src dst f 1 = 1 := by
        have := hle 0; have := hle 1; have := hle 2; omega
      have hf1 : f 1 = f 0 + 1 := stepG_eq_one_imp src dst f 0 hs0
      have hf2 : f 2 = f 0 + 2 := by
        have h21 : f 2 = f 1 + 1 := stepG_eq_one_imp src dst f 1 hs1
        rw [h21, hf1]
        abel
      have hfc : f c = f 0 + c := by
        fin_cases c
        · simp
        · exact hf1
        · exact hf2
      refine ⟨haS, ?_⟩
      rw [hσ a haS, ← hfv, hfc, hfu]

private lemma gadget_swap_translation (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (a0 a1 c : Fin 3) (hne : a0 ≠ a1)
    (hS : ∀ x : Fin 3, x ∈ S ↔ x = a0 ∨ x = a1)
    (h0 : σ a0 = a1 + c) (h1 : σ a1 = a0 + c) :
    ∃ (h m : Nat) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
      (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x) ∧
      properG src dst g ∧
      ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
        ∃ f : Fin (h + 1) → Fin 3,
          properG src dst f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
          ∀ z : Fin m → Int, circG src dst z →
            (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst g e := by
  let src : Fin 4 → Fin 4 := fun e => e
  let dst : Fin 4 → Fin 4 := fun e =>
    match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
  let v : Fin 4 := ⟨c.val, by have := c.isLt; omega⟩
  let g : Fin 4 → Fin 3 := fun x =>
    match x with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  let A : Fin 4 → Fin 3 → Bool := fun x y =>
    if x = 0 ∨ x = 3 then decide (y ∈ S) else true
  refine ⟨3, 4, src, dst, 3, v, g, A, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩).tail ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨3, Or.inr ⟨rfl, rfl⟩⟩
  · intro e
    fin_cases e <;> decide
  · intro a b
    have hg_step0 : stepG src dst g 0 = 1 := by decide
    have hg_step1 : stepG src dst g 1 = 1 := by decide
    have hg_step2 : stepG src dst g 2 = 1 := by decide
    have hcirc_z3 : ∀ z : Fin 4 → Int, circG src dst z → z 3 = 0 := by
      intro z hz
      have h3 := hz 3
      simp [src, dst, Fin.sum_univ_four] at h3
      exact h3
    constructor
    · rintro ⟨haS, rfl⟩
      let a' : Fin 3 := if a = a0 then a1 else a0
      have ha'_mem : a' ∈ S := by
        rw [hS]
        by_cases ha0 : a = a0 <;> simp [a', ha0]
      have ha'_ne : a ≠ a' := by
        rcases (hS a).mp haS with rfl | rfl
        · simp [a', hne]
        · simp [a', Ne.symm hne]
      have hsigma_a : σ a = a' + c := by
        rcases (hS a).mp haS with rfl | rfl
        · simp [a', h0]
        · simp [a', Ne.symm hne, h1]
      let f : Fin 4 → Fin 3 := fun x =>
        match x with
        | ⟨0, _⟩ => a'
        | ⟨1, _⟩ => a' + 1
        | ⟨2, _⟩ => a' + 2
        | ⟨3, _⟩ => a
      have hf_step0 : stepG src dst f 0 = 1 := by
        unfold stepG
        have hcond : ((f (src 0)).val + 1) % 3 = (f (dst 0)).val := by
          rw [fin3_step_one_iff]
        simp [hcond]
      have hf_step1 : stepG src dst f 1 = 1 := by
        unfold stepG
        have hcond : ((f (src 1)).val + 1) % 3 = (f (dst 1)).val := by
          rw [fin3_step_one_iff]; dsimp [f, src, dst]; abel
        simp [hcond]
      have hf_step2 : stepG src dst f 2 = 1 := by
        unfold stepG
        have hcond : ((f (src 2)).val + 1) % 3 = (f (dst 2)).val := by
          rw [fin3_step_one_iff]
          exact (fin3_add_two_add_one a').symm
        simp [hcond]
      refine ⟨f, ?_, ?_, rfl, ?_, ?_⟩
      · intro e
        fin_cases e
        · exact fin3_ne_add_one a'
        · exact fin3_add_one_ne_add_two a'
        · exact fin3_add_two_ne_self a'
        · exact ha'_ne
      · intro x
        fin_cases x
        · simp [A, f, ha'_mem]
        · simp [A]
        · simp [A]
        · simp [A, f, haS]
      · rw [hsigma_a]
        fin_cases c <;> simp [v, f]
      · intro z hz
        have hz3 := hcirc_z3 z hz
        simp [Fin.sum_univ_four, hz3, hf_step0, hf_step1, hf_step2, hg_step0, hg_step1, hg_step2]
    · rintro ⟨f, hfp, hA, hfu, hfv, hwind⟩
      have haS : a ∈ S := by
        have h3 := hA 3
        rw [hfu] at h3
        simpa [A] using h3
      have hf0S : f 0 ∈ S := by
        have h0A := hA 0
        simpa [A] using h0A
      have hne30 : f 3 ≠ f 0 := hfp 3
      rw [hfu] at hne30
      have hsigma_a : σ a = f 0 + c := by
        rcases (hS a).mp haS with rfl | rfl <;> rcases (hS (f 0)).mp hf0S with h0e | h0e
        · exact absurd h0e.symm hne30
        · rw [h0, h0e]
        · rw [h1, h0e]
        · exact absurd h0e.symm hne30
      let z0 : Fin 4 → Int := fun e => if e = 3 then 0 else 1
      have hz0 : circG src dst z0 := by
        intro x
        fin_cases x <;> decide
      have hw := hwind z0 hz0
      have hsum_g : (∑ e : Fin 4, z0 e * stepG src dst g e) = 3 := by
        simp [Fin.sum_univ_four, z0, hg_step0, hg_step1, hg_step2]
      have hsum_f : (∑ e : Fin 4, z0 e * stepG src dst f e) =
          stepG src dst f 0 + stepG src dst f 1 + stepG src dst f 2 := by
        simp [Fin.sum_univ_four, z0]
      rw [hsum_g, hsum_f] at hw
      have hle : ∀ e : Fin 4, stepG src dst f e ≤ 1 := by
        intro e; unfold stepG; split_ifs <;> omega
      have hs0 : stepG src dst f 0 = 1 := by
        have := hle 0; have := hle 1; have := hle 2; omega
      have hs1 : stepG src dst f 1 = 1 := by
        have := hle 0; have := hle 1; have := hle 2; omega
      have hf1 : f 1 = f 0 + 1 := stepG_eq_one_imp src dst f 0 hs0
      have hf2 : f 2 = f 0 + 2 := by
        have h21 : f 2 = f 1 + 1 := stepG_eq_one_imp src dst f 1 hs1
        rw [h21, hf1]
        abel
      have hfv_eq : f v = f 0 + c := by
        fin_cases c
        · simp [v]
        · exact hf1
        · exact hf2
      refine ⟨haS, ?_⟩
      rw [hsigma_a, ← hfv, hfv_eq]

private lemma circ_dec_iff {h m : Nat} (dec : ∀ P : Prop, Decidable P)
    (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int) :
    (∀ x : Fin (h + 1),
      (∑ e : Fin m, @ite Int (src e = x) (dec _) (z e) 0) =
        ∑ e : Fin m, @ite Int (dst e = x) (dec _) (z e) 0) ↔
    circG src dst z := by
  refine forall_congr' fun x => ?_
  have hs : (∑ e : Fin m, @ite Int (src e = x) (dec _) (z e) 0) =
      ∑ e : Fin m, @ite Int (src e = x) (instDecidableEqFin (h + 1) (src e) x) (z e) 0 :=
    Finset.sum_congr rfl fun e _ => by congr 1
  have hd : (∑ e : Fin m, @ite Int (dst e = x) (dec _) (z e) 0) =
      ∑ e : Fin m, @ite Int (dst e = x) (instDecidableEqFin (h + 1) (dst e) x) (z e) 0 :=
    Finset.sum_congr rfl fun e _ => by congr 1
  exact ⟨fun h => hs.symm.trans (h.trans hd), fun h => hs.trans (h.trans hd.symm)⟩

private lemma step_dec_eq {h m : Nat} (dec : ∀ P : Prop, Decidable P)
    (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) (e : Fin m) :
    @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (dec _) (1 : Int) (-1) =
      stepG src dst f e := by
  unfold stepG
  congr 1

private theorem main_proof :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)),
  (∃ (h m : Nat) (src dst : Fin m → Fin (h+1)) (u v : Fin (h+1))
      (g : Fin (h+1) → Fin 3) (A : Fin (h+1) → Fin 3 → Bool),
    let V := Fin (h+1)
    let adj := fun x y : V => ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)
    let proper := fun f : V → Fin 3 => ∀ e, f (src e) ≠ f (dst e)
    let circ := fun (z : Fin m → Int) => ∀ x : V,
      (∑ e : Fin m, if src e = x then z e else 0) = ∑ e : Fin m, if dst e = x then z e else 0
    let step := fun (f : V → Fin 3) (e : Fin m) =>
      if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
    (∀ x : V, Relation.ReflTransGen adj 0 x) ∧ proper g ∧
    ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
      ∃ f : V → Fin 3, proper f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
        ∀ z, circ z → (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
  ↔ S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a+c := by
  intro σ S
  constructor
  · rintro ⟨h, m, src, dst, u, v, g, A, hconn, _, hchar⟩
    refine necessity σ S h m src dst u v g A hconn (fun a b => ?_)
    rw [hchar a b]
    constructor
    · rintro ⟨f, hfp, hfA, hfu, hfv, hwind⟩
      refine ⟨f, hfp, hfA, hfu, hfv, fun z hz => ?_⟩
      have hw := hwind z ((circ_dec_iff Classical.propDecidable src dst z).mpr hz)
      have hl : (∑ e : Fin m, z e * stepG src dst f e) =
          ∑ e : Fin m, z e *
            @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1) :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      have hr : (∑ e : Fin m, z e * stepG src dst g e) =
          ∑ e : Fin m, z e *
            @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1) :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      rw [hl, hr]
      exact hw
    · rintro ⟨f, hfp, hfA, hfu, hfv, hwind⟩
      refine ⟨f, hfp, hfA, hfu, hfv, fun z hz => ?_⟩
      have hw := hwind z ((circ_dec_iff Classical.propDecidable src dst z).mp hz)
      have hl : (∑ e : Fin m, z e *
            @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1)) =
          ∑ e : Fin m, z e * stepG src dst f e :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      have hr : (∑ e : Fin m, z e *
            @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1)) =
          ∑ e : Fin m, z e * stepG src dst g e :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      rw [hl, hr]
      exact hw
  · intro hrhs
    have hbuilt :
        ∃ (h m : Nat) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
          (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
          (∀ x : Fin (h + 1), Relation.ReflTransGen (adjG src dst) 0 x) ∧
          properG src dst g ∧
          ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
            ∃ f : Fin (h + 1) → Fin 3,
              properG src dst f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
              ∀ z : Fin m → Int, circG src dst z →
                (∑ e : Fin m, z e * stepG src dst f e) = ∑ e : Fin m, z e * stepG src dst g e := by
      rcases fin3_perm_dichotomy σ S hrhs with ⟨c, hc⟩ | ⟨a0, a1, c, hne, hS, h0, h1⟩
      · exact gadget_translation σ S c hc
      · exact gadget_swap_translation σ S a0 a1 c hne hS h0 h1
    rcases hbuilt with ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hchar⟩
    refine ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
    rw [hchar a b]
    constructor
    · rintro ⟨f, hfp, hfA, hfu, hfv, hwind⟩
      refine ⟨f, hfp, hfA, hfu, hfv, fun z hz => ?_⟩
      have hw := hwind z ((circ_dec_iff Classical.propDecidable src dst z).mp hz)
      have hl : (∑ e : Fin m, z e *
            @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1)) =
          ∑ e : Fin m, z e * stepG src dst f e :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      have hr : (∑ e : Fin m, z e *
            @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1)) =
          ∑ e : Fin m, z e * stepG src dst g e :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      rw [hl, hr]
      exact hw
    · rintro ⟨f, hfp, hfA, hfu, hfv, hwind⟩
      refine ⟨f, hfp, hfA, hfu, hfv, fun z hz => ?_⟩
      have hw := hwind z ((circ_dec_iff Classical.propDecidable src dst z).mpr hz)
      have hl : (∑ e : Fin m, z e * stepG src dst f e) =
          ∑ e : Fin m, z e *
            @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1) :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      have hr : (∑ e : Fin m, z e * stepG src dst g e) =
          ∑ e : Fin m, z e *
            @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val) (Classical.propDecidable _) (1 : Int) (-1) :=
        Finset.sum_congr rfl fun e _ => by rw [step_dec_eq Classical.propDecidable]
      rw [hl, hr]
      exact hw

end PEqualNP.Outside.L_lib_1857_aux

theorem PEqualNP.Outside.L_lib_1857 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)),
  (∃ (h m : Nat) (src dst : Fin m → Fin (h+1)) (u v : Fin (h+1))
      (g : Fin (h+1) → Fin 3) (A : Fin (h+1) → Fin 3 → Bool),
    let V := Fin (h+1)
    let adj := fun x y : V => ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)
    let proper := fun f : V → Fin 3 => ∀ e, f (src e) ≠ f (dst e)
    let circ := fun (z : Fin m → Int) => ∀ x : V,
      (∑ e : Fin m, if src e = x then z e else 0) = ∑ e : Fin m, if dst e = x then z e else 0
    let step := fun (f : V → Fin 3) (e : Fin m) =>
      if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
    (∀ x : V, Relation.ReflTransGen adj 0 x) ∧ proper g ∧
    ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
      ∃ f : V → Fin 3, proper f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
        ∀ z, circ z → (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
  ↔ S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a+c := by
  exact PEqualNP.Outside.L_lib_1857_aux.main_proof

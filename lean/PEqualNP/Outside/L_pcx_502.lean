import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_502_aux

noncomputable section

open Classical

private def sigOf {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  let I := Finset.univ.filter (fun i => (i, π i) ∈ A)
  (I, I.image (fun i => π i))

private def matchOf {n : Nat} (A x y : Finset (Fin n × Fin n)) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, (i, π i) ∈ (if (i, π i) ∈ A then x else y)

private def coverOf {n : Nat} (A : Finset (Fin n × Fin n)) (s : Nat) : Prop :=
  ∃ U V : Fin s → Finset (Fin n × Fin n) → Prop,
    ∀ x y, matchOf A x y ↔ ∃ j, U j x ∧ V j y

private lemma sigOf_card_eq {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    (sigOf A π).1.card = (sigOf A π).2.card := by
  unfold sigOf
  dsimp only
  rw [Finset.card_image_of_injective _ π.injective]

private lemma cover_of_ge {n : Nat} (A : Finset (Fin n × Fin n)) (s : Nat)
    (hle : (Finset.univ.image (sigOf A)).card ≤ s) : coverOf A s := by
  let S : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ.image (sigOf A)
  have hSne : S.Nonempty := ⟨sigOf A (Equiv.refl (Fin n)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hQpos : 0 < S.card := Finset.card_pos.mpr hSne
  let e : S ≃ Fin S.card := S.equivFin
  let pick : Fin s → Finset (Fin n) × Finset (Fin n) :=
    fun j => if h : j.val < S.card then (e.symm ⟨j.val, h⟩).1 else (e.symm ⟨0, hQpos⟩).1
  let U : Fin s → Finset (Fin n × Fin n) → Prop := fun j x =>
    ∃ σ : Equiv.Perm (Fin n), (pick j).1.image σ = (pick j).2 ∧
      ∀ i ∈ (pick j).1, (i, σ i) ∈ A ∧ (i, σ i) ∈ x
  let V : Fin s → Finset (Fin n × Fin n) → Prop := fun j y =>
    ∃ τ : Equiv.Perm (Fin n), (pick j).1.image τ = (pick j).2 ∧
      ∀ i ∉ (pick j).1, (i, τ i) ∉ A ∧ (i, τ i) ∈ y
  refine ⟨U, V, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨π, hπ⟩
    have hmem : sigOf A π ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ π)
    let idx : Fin S.card := e ⟨sigOf A π, hmem⟩
    let j : Fin s := ⟨idx.val, lt_of_lt_of_le idx.isLt hle⟩
    have hpick : pick j = sigOf A π := by
      dsimp only [pick, j]
      rw [dif_pos idx.isLt]
      have h1 : (⟨idx.val, idx.isLt⟩ : Fin S.card) = idx := Fin.eta idx idx.isLt
      rw [h1]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨sigOf A π, hmem⟩)
    refine ⟨j, ⟨π, ?_, ?_⟩, ⟨π, ?_, ?_⟩⟩
    · rw [hpick]; rfl
    · intro i hi
      rw [hpick] at hi
      have hA : (i, π i) ∈ A := (Finset.mem_filter.mp hi).2
      have hxy := hπ i
      rw [if_pos hA] at hxy
      exact ⟨hA, hxy⟩
    · rw [hpick]; rfl
    · intro i hi
      rw [hpick] at hi
      have hA : (i, π i) ∉ A := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hxy := hπ i
      rw [if_neg hA] at hxy
      exact ⟨hA, hxy⟩
  · rintro ⟨j, ⟨σ, hσimg, hσ⟩, ⟨τ, hτimg, hτ⟩⟩
    let I := (pick j).1
    let f : Fin n → Fin n := fun i => if i ∈ I then σ i else τ i
    have hinj : Function.Injective f := by
      intro i1 i2 heq
      dsimp only [f] at heq
      by_cases h1 : i1 ∈ I <;> by_cases h2 : i2 ∈ I
      · rw [if_pos h1, if_pos h2] at heq; exact σ.injective heq
      · rw [if_pos h1, if_neg h2] at heq
        have hm1 : σ i1 ∈ (pick j).2 := hσimg ▸ Finset.mem_image_of_mem σ h1
        rw [← hτimg] at hm1
        obtain ⟨i', hi', hτi'⟩ := Finset.mem_image.mp hm1
        have : τ i' = τ i2 := hτi'.trans heq
        have : i' = i2 := τ.injective this
        exact absurd (this ▸ hi') h2
      · rw [if_neg h1, if_pos h2] at heq
        have hm2 : σ i2 ∈ (pick j).2 := hσimg ▸ Finset.mem_image_of_mem σ h2
        rw [← hτimg] at hm2
        obtain ⟨i', hi', hτi'⟩ := Finset.mem_image.mp hm2
        have : τ i' = τ i1 := hτi'.trans heq.symm
        have : i' = i1 := τ.injective this
        exact absurd (this ▸ hi') h1
      · rw [if_neg h1, if_neg h2] at heq; exact τ.injective heq
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨π, fun i => ?_⟩
    have hπi : π i = f i := rfl
    rw [hπi]
    dsimp only [f]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      obtain ⟨hA, hx⟩ := hσ i hi
      simp [hA, hx]
    · simp only [hi, ↓reduceIte]
      obtain ⟨hA, hy⟩ := hτ i hi
      simp [hA, hy]

private lemma le_of_cover {n : Nat} (A : Finset (Fin n × Fin n)) (s : Nat)
    (hcov : coverOf A s) : (Finset.univ.image (sigOf A)).card ≤ s := by
  obtain ⟨U, V, hUV⟩ := hcov
  let xOf : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) :=
    fun π => (Finset.univ.filter (fun i => (i, π i) ∈ A)).image (fun i => (i, π i))
  let yOf : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) :=
    fun π => (Finset.univ.filter (fun i => (i, π i) ∉ A)).image (fun i => (i, π i))
  have hx_card : ∀ π, (xOf π).card = (sigOf A π).1.card := by
    intro π
    refine Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  have hy_card : ∀ π, (yOf π).card + (sigOf A π).1.card = n := by
    intro π
    have h1 : (yOf π).card = (Finset.univ.filter (fun i : Fin n => (i, π i) ∉ A)).card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
    rw [h1]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => (i, π i) ∉ A))
        (Finset.univ.filter (fun i : Fin n => (i, π i) ∈ A)) :=
      Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : Finset.univ.filter (fun i : Fin n => (i, π i) ∉ A) ∪
        Finset.univ.filter (fun i : Fin n => (i, π i) ∈ A) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h2 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h2
    unfold sigOf; dsimp only; omega
  have hxy_disj : ∀ π1 π2, Disjoint (xOf π1) (yOf π2) := by
    intro π1 π2
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp h2
    have hA1 : (i1, π1 i1) ∈ A := (Finset.mem_filter.mp hi1).2
    have hA2 : (i2, π2 i2) ∉ A := (Finset.mem_filter.mp hi2).2
    rw [← heq] at hA1
    exact hA2 hA1
  have hrect_eq : ∀ (j : Fin s) (π1 π2 : Equiv.Perm (Fin n)),
      U j (xOf π1) → V j (yOf π1) → U j (xOf π2) → V j (yOf π2) →
      sigOf A π1 = sigOf A π2 := by
    intro j π1 π2 hu1 hv1 hu2 hv2
    have hm12 : matchOf A (xOf π1) (yOf π2) := (hUV _ _).mpr ⟨j, hu1, hv2⟩
    have hm21 : matchOf A (xOf π2) (yOf π1) := (hUV _ _).mpr ⟨j, hu2, hv1⟩
    obtain ⟨ρ1, hρ1⟩ := hm12
    obtain ⟨ρ2, hρ2⟩ := hm21
    let g1 : Finset (Fin n × Fin n) := Finset.univ.image (fun i => (i, ρ1 i))
    let g2 : Finset (Fin n × Fin n) := Finset.univ.image (fun i => (i, ρ2 i))
    have hg1_card : g1.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hg2_card : g2.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hg1_sub : g1 ⊆ xOf π1 ∪ yOf π2 := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have h := hρ1 i
      by_cases hA : (i, ρ1 i) ∈ A
      · rw [if_pos hA] at h; exact Finset.mem_union_left _ h
      · rw [if_neg hA] at h; exact Finset.mem_union_right _ h
    have hg2_sub : g2 ⊆ xOf π2 ∪ yOf π1 := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      have h := hρ2 i
      by_cases hA : (i, ρ2 i) ∈ A
      · rw [if_pos hA] at h; exact Finset.mem_union_left _ h
      · rw [if_neg hA] at h; exact Finset.mem_union_right _ h
    have hcard12 : (xOf π1 ∪ yOf π2).card = (xOf π1).card + (yOf π2).card :=
      Finset.card_union_of_disjoint (hxy_disj π1 π2)
    have hcard21 : (xOf π2 ∪ yOf π1).card = (xOf π2).card + (yOf π1).card :=
      Finset.card_union_of_disjoint (hxy_disj π2 π1)
    have hle12 : n ≤ (xOf π1).card + (yOf π2).card := by
      calc n = g1.card := hg1_card.symm
        _ ≤ (xOf π1 ∪ yOf π2).card := Finset.card_le_card hg1_sub
        _ = (xOf π1).card + (yOf π2).card := hcard12
    have hle21 : n ≤ (xOf π2).card + (yOf π1).card := by
      calc n = g2.card := hg2_card.symm
        _ ≤ (xOf π2 ∪ yOf π1).card := Finset.card_le_card hg2_sub
        _ = (xOf π2).card + (yOf π1).card := hcard21
    have hIeq_card : (sigOf A π1).1.card = (sigOf A π2).1.card := by
      have := hx_card π1; have := hx_card π2; have := hy_card π1; have := hy_card π2
      omega
    have hg1_eq : g1 = xOf π1 ∪ yOf π2 := by
      refine Finset.eq_of_subset_of_card_le hg1_sub ?_
      rw [hcard12, hg1_card, hx_card π1]
      have := hy_card π2
      omega
    have hIsub : (sigOf A π1).1 ⊆ (sigOf A π2).1 := by
      intro i hi1
      have h1x : (i, π1 i) ∈ xOf π1 := Finset.mem_image_of_mem _ hi1
      have h1g : (i, π1 i) ∈ g1 := hg1_eq ▸ Finset.mem_union_left _ h1x
      obtain ⟨i', _, h1eq⟩ := Finset.mem_image.mp h1g
      have hi' : i' = i := (Prod.mk.inj h1eq).1
      have hρ1i : ρ1 i = π1 i := by subst hi'; exact (Prod.mk.inj h1eq).2
      by_contra hi2
      have hni2 : i ∈ Finset.univ.filter (fun k => (k, π2 k) ∉ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hA =>
          hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩)⟩
      have h2y : (i, π2 i) ∈ yOf π2 := Finset.mem_image_of_mem _ hni2
      have h2g : (i, π2 i) ∈ g1 := hg1_eq ▸ Finset.mem_union_right _ h2y
      obtain ⟨i'', _, h2eq⟩ := Finset.mem_image.mp h2g
      have hi'' : i'' = i := (Prod.mk.inj h2eq).1
      have hρ1i2 : ρ1 i = π2 i := by subst hi''; exact (Prod.mk.inj h2eq).2
      have hpeq : (i, π1 i) = (i, π2 i) := Prod.ext rfl (hρ1i.symm.trans hρ1i2)
      exact Finset.disjoint_left.mp (hxy_disj π1 π2) h1x (hpeq ▸ h2y)
    have hIeq : (sigOf A π1).1 = (sigOf A π2).1 :=
      Finset.eq_of_subset_of_card_le hIsub (le_of_eq hIeq_card.symm)
    have hJsub : (sigOf A π1).2 ⊆ (sigOf A π2).2 := by
      intro c hc1
      obtain ⟨i1, hi1, hπ1i1⟩ := Finset.mem_image.mp hc1
      have h1x : (i1, c) ∈ xOf π1 := hπ1i1 ▸ Finset.mem_image_of_mem _ hi1
      have h1g : (i1, c) ∈ g1 := hg1_eq ▸ Finset.mem_union_left _ h1x
      obtain ⟨i1', _, h1eq⟩ := Finset.mem_image.mp h1g
      have hi1' : i1' = i1 := (Prod.mk.inj h1eq).1
      have hρ1i1 : ρ1 i1 = c := by subst hi1'; exact (Prod.mk.inj h1eq).2
      by_contra hc2
      let i2 := π2.symm c
      have hπ2i2 : π2 i2 = c := π2.apply_symm_apply c
      have hi2 : i2 ∉ (sigOf A π2).1 := fun h =>
        hc2 (Finset.mem_image.mpr ⟨i2, h, hπ2i2⟩)
      have hni2 : i2 ∈ Finset.univ.filter (fun k => (k, π2 k) ∉ A) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i2, fun hA =>
          hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i2, hA⟩)⟩
      have h2y : (i2, c) ∈ yOf π2 := hπ2i2 ▸ Finset.mem_image_of_mem _ hni2
      have h2g : (i2, c) ∈ g1 := hg1_eq ▸ Finset.mem_union_right _ h2y
      obtain ⟨i2', _, h2eq⟩ := Finset.mem_image.mp h2g
      have hi2' : i2' = i2 := (Prod.mk.inj h2eq).1
      have hρ1i2 : ρ1 i2 = c := by subst hi2'; exact (Prod.mk.inj h2eq).2
      have hi12 : i1 = i2 := ρ1.injective (hρ1i1.trans hρ1i2.symm)
      exact Finset.disjoint_left.mp (hxy_disj π1 π2) h1x (hi12 ▸ h2y)
    have hJeq : (sigOf A π1).2 = (sigOf A π2).2 := by
      refine Finset.eq_of_subset_of_card_le hJsub ?_
      rw [← sigOf_card_eq A π1, ← sigOf_card_eq A π2, hIeq_card]
    exact Prod.ext hIeq hJeq
  have hmatch_self : ∀ π : Equiv.Perm (Fin n), matchOf A (xOf π) (yOf π) := by
    intro π
    refine ⟨π, fun i => ?_⟩
    by_cases hA : (i, π i) ∈ A
    · rw [if_pos hA]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩)
    · rw [if_neg hA]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩)
  let S := Finset.univ.image (sigOf A)
  have hex_rep : ∀ σ : S, ∃ π : Equiv.Perm (Fin n), sigOf A π = σ.1 := by
    intro ⟨σ, hσ⟩
    obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp hσ
    exact ⟨π, hπ⟩
  let rep : S → Equiv.Perm (Fin n) := fun σ => Classical.choose (hex_rep σ)
  have hrep : ∀ σ : S, sigOf A (rep σ) = σ.1 := fun σ => Classical.choose_spec (hex_rep σ)
  have hex_j : ∀ σ : S, ∃ j : Fin s, U j (xOf (rep σ)) ∧ V j (yOf (rep σ)) :=
    fun σ => (hUV _ _).mp (hmatch_self (rep σ))
  let toFin : S → Fin s := fun σ => Classical.choose (hex_j σ)
  have htoFin : ∀ σ : S, U (toFin σ) (xOf (rep σ)) ∧ V (toFin σ) (yOf (rep σ)) :=
    fun σ => Classical.choose_spec (hex_j σ)
  have hinj : Function.Injective toFin := by
    intro σ1 σ2 heq
    have h1 := htoFin σ1
    have h2 := htoFin σ2
    rw [heq] at h1
    have hsig := hrect_eq (toFin σ2) (rep σ1) (rep σ2) h1.1 h1.2 h2.1 h2.2
    rw [hrep σ1, hrep σ2] at hsig
    exact Subtype.ext hsig
  have hcard := Fintype.card_le_of_injective toFin hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

private lemma fiber_card_le {n : Nat} (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => I.image π = J)).card ≤
      I.card.factorial * (n - I.card).factorial := by
  let Ic : Finset (Fin n) := Finset.univ \ I
  let Jc : Finset (Fin n) := Finset.univ \ J
  have hIc_card : Ic.card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hJc_card : Jc.card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIJ]
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => I.image π = J)
  let toPair : F → (↑I ≃ ↑J) × (↑Ic ≃ ↑Jc) := fun ⟨π, hπ⟩ =>
    have himg : I.image π = J := (Finset.mem_filter.mp hπ).2
    have h1_mem : ∀ x : ↑I, π x.1 ∈ J := fun x => himg ▸ Finset.mem_image_of_mem π x.2
    have h1_inv : ∀ y : ↑J, π.symm y.1 ∈ I := by
      intro y
      have hy : y.1 ∈ I.image π := by rw [himg]; exact y.2
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      have : π.symm y.1 = x := by rw [← hxy]; exact π.symm_apply_apply x
      rw [this]; exact hx
    let e1 : ↑I ≃ ↑J :=
      { toFun := fun x => ⟨π x.1, h1_mem x⟩
        invFun := fun y => ⟨π.symm y.1, h1_inv y⟩
        left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
    have h2_mem : ∀ x : ↑Ic, π x.1 ∈ Jc := by
      intro x
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hJ => ?_⟩
      have hxI : x.1 ∈ I := by
        have := h1_inv ⟨π x.1, hJ⟩
        simpa using this
      exact (Finset.mem_sdiff.mp x.2).2 hxI
    have h2_inv : ∀ y : ↑Jc, π.symm y.1 ∈ Ic := by
      intro y
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hI => ?_⟩
      have hyJ : y.1 ∈ J := by
        have := h1_mem ⟨π.symm y.1, hI⟩
        simpa using this
      exact (Finset.mem_sdiff.mp y.2).2 hyJ
    let e2 : ↑Ic ≃ ↑Jc :=
      { toFun := fun x => ⟨π x.1, h2_mem x⟩
        invFun := fun y => ⟨π.symm y.1, h2_inv y⟩
        left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
    (e1, e2)
  have hinj : Function.Injective toPair := by
    rintro ⟨π1, h1⟩ ⟨π2, h2⟩ heq
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg Prod.snd heq
    by_cases hx : x ∈ I
    · have := congrArg (fun (e : ↑I ≃ ↑J) => (e ⟨x, hx⟩).1) he1
      exact this
    · have hxc : x ∈ Ic := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have := congrArg (fun (e : ↑Ic ≃ ↑Jc) => (e ⟨x, hxc⟩).1) he2
      exact this
  have hle := Fintype.card_le_of_injective toPair hinj
  rw [Fintype.card_coe, Fintype.card_prod] at hle
  have hc1 : Fintype.card (↑I ≃ ↑J) = I.card.factorial := by
    have eI : ↑I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
    have eJ : ↑J ≃ Fin I.card := Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hIJ.symm)
    have hbij : (↑I ≃ ↑J) ≃ Equiv.Perm (Fin I.card) :=
      { toFun := fun e => eI.symm.trans (e.trans eJ)
        invFun := fun p => eI.trans (p.trans eJ.symm)
        left_inv := fun e => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr hbij, Fintype.card_perm, Fintype.card_fin]
  have hc2 : Fintype.card (↑Ic ≃ ↑Jc) = (n - I.card).factorial := by
    have eIc : ↑Ic ≃ Fin (n - I.card) :=
      Fintype.equivFinOfCardEq ((Fintype.card_coe Ic).trans hIc_card)
    have eJc : ↑Jc ≃ Fin (n - I.card) :=
      Fintype.equivFinOfCardEq ((Fintype.card_coe Jc).trans hJc_card)
    have hbij : (↑Ic ≃ ↑Jc) ≃ Equiv.Perm (Fin (n - I.card)) :=
      { toFun := fun e => eIc.symm.trans (e.trans eJc)
        invFun := fun p => eIc.trans (p.trans eJc.symm)
        left_inv := fun e => by ext x; simp
        right_inv := fun p => by ext x; simp }
    rw [Fintype.card_congr hbij, Fintype.card_perm, Fintype.card_fin]
  rw [hc1, hc2] at hle
  exact hle

private def hitsOf {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : Nat :=
  (Finset.univ.filter (fun i => (i, π i) ∈ A)).card

private lemma sum_choose_hits_le {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ π : Equiv.Perm (Fin n), n.choose (hitsOf A π) ≤
      (Finset.univ.image (sigOf A)).card * n.factorial := by
  let S := Finset.univ.image (sigOf A)
  have hpart : ∑ π : Equiv.Perm (Fin n), n.choose (hitsOf A π) =
      ∑ σ ∈ S, ∑ π ∈ Finset.univ.filter (fun π => sigOf A π = σ), n.choose (hitsOf A π) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro π _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ π)
  rw [hpart]
  calc ∑ σ ∈ S, ∑ π ∈ Finset.univ.filter (fun π => sigOf A π = σ), n.choose (hitsOf A π)
      ≤ ∑ _σ ∈ S, n.factorial := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        obtain ⟨π0, _, rfl⟩ := Finset.mem_image.mp hσ
        have hconst : ∀ π ∈ Finset.univ.filter (fun π => sigOf A π = sigOf A π0),
            n.choose (hitsOf A π) = n.choose (sigOf A π0).1.card := by
          intro π hπ
          have heq := (Finset.mem_filter.mp hπ).2
          have h1 : hitsOf A π = (sigOf A π).1.card := rfl
          rw [h1, heq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hsub : Finset.univ.filter (fun π => sigOf A π = sigOf A π0) ⊆
            Finset.univ.filter (fun π => (sigOf A π0).1.image π = (sigOf A π0).2) := by
          intro π hπ
          have heq := (Finset.mem_filter.mp hπ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          rw [← h1]
          exact h2
        have hfc : (Finset.univ.filter (fun π => sigOf A π = sigOf A π0)).card ≤
            (sigOf A π0).1.card.factorial * (n - (sigOf A π0).1.card).factorial :=
          le_trans (Finset.card_le_card hsub)
            (fiber_card_le (sigOf A π0).1 (sigOf A π0).2 (sigOf_card_eq A π0))
        have hleI : (sigOf A π0).1.card ≤ n := by
          have := Finset.card_le_univ (sigOf A π0).1
          simpa using this
        calc (Finset.univ.filter (fun π => sigOf A π = sigOf A π0)).card *
              n.choose (sigOf A π0).1.card
            ≤ (sigOf A π0).1.card.factorial * (n - (sigOf A π0).1.card).factorial *
              n.choose (sigOf A π0).1.card := Nat.mul_le_mul_right _ hfc
          _ = n.choose (sigOf A π0).1.card * (sigOf A π0).1.card.factorial *
              (n - (sigOf A π0).1.card).factorial := by ring
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hleI
    _ = S.card * n.factorial := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_perm_fix1 {n : Nat} (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card = (n - 1).factorial := by
  have heq_all : ∀ j1 j2 : Fin n,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j1)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j2)).card := by
    intro j1 j2
    refine Finset.card_bij (fun π _ => Equiv.swap j1 j2 * π) ?_ ?_ ?_
    · intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [(Finset.mem_filter.mp hπ).2]
    · intro π1 _ π2 _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap j1 j2 * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [(Finset.mem_filter.mp hπ).2]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum : ∑ j' : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j')).card =
      n.factorial := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
        (fun j' => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j')) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      refine Finset.disjoint_left.mpr fun π ha hb =>
        hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [← Finset.card_biUnion hdisj]
    have huniv : Finset.univ.biUnion
        (fun j' : Fin n => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j')) =
        Finset.univ := by
      ext π; simp
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hconst : ∑ j' : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j')).card =
      n * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card := by
    rw [Finset.sum_congr rfl (fun j' _ => heq_all j' j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hfac : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hconst, hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

private lemma card_perm_fix2 {n : Nat} (hn : 2 ≤ n) {i1 i2 j1 j2 : Fin n}
    (hi : i1 ≠ i2) (hj : j1 ≠ j2) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = j2)).card =
      (n - 2).factorial := by
  have heq_all : ∀ k1 k2 : Fin n, k1 ≠ j1 → k2 ≠ j1 →
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k1)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k2)).card := by
    intro k1 k2 hk1 hk2
    refine Finset.card_bij (fun π _ => Equiv.swap k1 k2 * π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [h1, Equiv.swap_apply_of_ne_of_ne hk1.symm hk2.symm]
      · simp [h2]
    · intro π1 _ π2 _ h
      exact mul_left_cancel h
    · intro π hπ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hπ).2
      refine ⟨Equiv.swap k1 k2 * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [h1, Equiv.swap_apply_of_ne_of_ne hk1.symm hk2.symm]
      · simp [h2]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j1,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k)).card =
      (n - 1).factorial := by
    have hdisj : Set.PairwiseDisjoint (((Finset.univ : Finset (Fin n)).erase j1) : Set (Fin n))
        (fun k => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      refine Finset.disjoint_left.mpr fun π ha hb =>
        hab ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)
    rw [← Finset.card_biUnion hdisj]
    have heq : ((Finset.univ : Finset (Fin n)).erase j1).biUnion
        (fun k => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1) := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, _, h1, _⟩; exact h1
      · intro h1
        refine ⟨π i2, ?_, h1, rfl⟩
        intro heq2
        exact hi (π.injective (h1.trans heq2.symm))
    rw [heq, card_perm_fix1 (by omega) i1 j1]
  have hconst : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j1,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = k)).card =
      (n - 1) * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i1 = j1 ∧ π i2 = j2)).card := by
    rw [Finset.sum_congr rfl (fun k hk => heq_all k j2 (Finset.mem_erase.mp hk).1 hj.symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j1), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  rw [hconst, hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

private lemma cauchy_int {n : Nat} (f : Fin n → Int) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : Int) * ∑ i : Fin n, (f i) ^ 2 := by
  have hnn : (0 : Int) ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * (n : Int) * (∑ i : Fin n, (f i) ^ 2) - 2 * (∑ i : Fin n, f i) ^ 2 := by
    have h1 : ∀ i j : Fin n, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := by
      intro i j; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma sum_hits_eq {n : Nat} (hn : 1 ≤ n) (A : Finset (Fin n × Fin n)) :
    ∑ π : Equiv.Perm (Fin n), hitsOf A π = (n - 1).factorial * A.card := by
  have hrew : ∀ π : Equiv.Perm (Fin n),
      hitsOf A π = ∑ i : Fin n, ∑ j : Fin n, if (i, j) ∈ A ∧ π i = j then 1 else 0 := by
    intro π
    unfold hitsOf
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hA : (i, π i) ∈ A
    · rw [if_pos hA]
      have h1 : ∑ j : Fin n, (if (i, j) ∈ A ∧ π i = j then (1 : Nat) else 0) =
          ∑ j : Fin n, (if π i = j then (1 : Nat) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : π i = j
        · subst hj; simp [hA]
        · simp [hj]
      rw [h1]; simp
    · rw [if_neg hA]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : π i = j
      · subst hj; simp [hA]
      · simp [hj]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  have hinner : ∀ i j : Fin n,
      (∑ π : Equiv.Perm (Fin n), if (i, j) ∈ A ∧ π i = j then (1 : Nat) else 0) =
      if (i, j) ∈ A then (n - 1).factorial else 0 := by
    intro i j
    by_cases hA : (i, j) ∈ A
    · simp only [hA, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      exact card_perm_fix1 hn i j
    · simp [hA]
  simp_rw [hinner]
  have hAcard : ∑ i : Fin n, ∑ j : Fin n, (if (i, j) ∈ A then (n - 1).factorial else 0) =
      (n - 1).factorial * A.card := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 2
    ext e; simp
  exact hAcard

private lemma variance_bound_int {n : Nat} (hn : 2 ≤ n) (A : Finset (Fin n × Fin n)) :
    (n : Int) ^ 2 * ((n : Int) - 1) *
      ∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 ≤
    (n.factorial : Int) *
      ((n : Int) ^ 4 + ((n : Int) - 2) * ((n : Int) ^ 2 - 2 * (A.card : Int)) ^ 2) := by
  let a : Fin n → Fin n → Int := fun i j => if (i, j) ∈ A then 1 else 0
  let rsum : Fin n → Int := fun i => ∑ j : Fin n, a i j
  let csum : Fin n → Int := fun j => ∑ i : Fin n, a i j
  have hM : (A.card : Int) = ∑ i : Fin n, ∑ j : Fin n, a i j := by
    rw [← Fintype.sum_prod_type']
    simp only [a]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e; simp
  have hMr : ∑ i : Fin n, rsum i = (A.card : Int) := hM.symm
  have hMc : ∑ j : Fin n, csum j = (A.card : Int) := by
    dsimp only [csum]; rw [Finset.sum_comm]; exact hM.symm
  have hT_eq : ∀ π : Equiv.Perm (Fin n), (hitsOf A π : Int) = ∑ i : Fin n, a i (π i) := by
    intro π
    unfold hitsOf
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by simp [a]
  have hsum1 : ∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) =
      ((n - 1).factorial : Int) * (A.card : Int) := by
    have h := sum_hits_eq (by omega) A
    exact_mod_cast h
  have hsum2 : ∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) ^ 2 =
      ((n - 1).factorial : Int) * (A.card : Int) +
      ((n - 2).factorial : Int) *
        ((A.card : Int) ^ 2 + (A.card : Int) - ∑ i : Fin n, (rsum i) ^ 2 -
          ∑ j : Fin n, (csum j) ^ 2) := by
    have hsq : ∀ π : Equiv.Perm (Fin n),
        (hitsOf A π : Int) ^ 2 =
        (hitsOf A π : Int) +
          ∑ i1 : Fin n, ∑ i2 : Fin n,
            if i1 ≠ i2 then a i1 (π i1) * a i2 (π i2) else 0 := by
      intro π
      rw [hT_eq π, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ i1 : Fin n,
          (∑ i2 : Fin n, a i1 (π i1) * a i2 (π i2)) =
          a i1 (π i1) + ∑ i2 : Fin n, if i1 ≠ i2 then a i1 (π i1) * a i2 (π i2) else 0 := by
        intro i1
        have hself : a i1 (π i1) * a i1 (π i1) = a i1 (π i1) := by
          dsimp only [a]; split_ifs <;> simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), hself]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i2; simp [ne_comm]
      simp_rw [hsplit, Finset.sum_add_distrib]
    simp_rw [hsq, Finset.sum_add_distrib, hsum1]
    congr 1
    have hoff : ∀ π : Equiv.Perm (Fin n),
        (∑ i1 : Fin n, ∑ i2 : Fin n, if i1 ≠ i2 then a i1 (π i1) * a i2 (π i2) else 0) =
        ∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
          if i1 ≠ i2 ∧ j1 ≠ j2 ∧ π i1 = j1 ∧ π i2 = j2 then a i1 j1 * a i2 j2 else 0 := by
      intro π
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
      by_cases hi : i1 ≠ i2
      · rw [if_pos hi]
        have hne : π i1 ≠ π i2 := fun h => hi (π.injective h)
        have h1 : (∑ j1 : Fin n, ∑ j2 : Fin n,
            if i1 ≠ i2 ∧ j1 ≠ j2 ∧ π i1 = j1 ∧ π i2 = j2 then a i1 j1 * a i2 j2 else 0) =
            ∑ j1 : Fin n, if π i1 = j1 then a i1 j1 * a i2 (π i2) else 0 := by
          refine Finset.sum_congr rfl fun j1 _ => ?_
          by_cases hj1 : π i1 = j1
          · subst hj1
            rw [if_pos rfl]
            have h2 : (∑ j2 : Fin n,
                if i1 ≠ i2 ∧ π i1 ≠ j2 ∧ π i1 = π i1 ∧ π i2 = j2 then a i1 (π i1) * a i2 j2
                else 0) =
                ∑ j2 : Fin n, if π i2 = j2 then a i1 (π i1) * a i2 j2 else 0 := by
              refine Finset.sum_congr rfl fun j2 _ => ?_
              by_cases hj2 : π i2 = j2
              · subst hj2; simp [hi, hne]
              · simp [hj2]
            rw [h2]; simp
          · rw [if_neg hj1]
            refine Finset.sum_eq_zero fun j2 _ => by simp [hj1]
        rw [h1]; simp
      · rw [if_neg hi]
        symm
        refine Finset.sum_eq_zero fun j1 _ => Finset.sum_eq_zero fun j2 _ => by simp [hi]
    simp_rw [hoff]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
    have hcount : ∀ i1 i2 j1 j2 : Fin n,
        (∑ π : Equiv.Perm (Fin n),
          if i1 ≠ i2 ∧ j1 ≠ j2 ∧ π i1 = j1 ∧ π i2 = j2 then a i1 j1 * a i2 j2 else 0) =
        ((n - 2).factorial : Int) * (if i1 ≠ i2 ∧ j1 ≠ j2 then a i1 j1 * a i2 j2 else 0) := by
      intro i1 i2 j1 j2
      by_cases hij : i1 ≠ i2 ∧ j1 ≠ j2
      · simp only [hij.1, hij.2, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast card_perm_fix2 hn hij.1 hij.2
      · have : ∀ π : Equiv.Perm (Fin n), ¬ (i1 ≠ i2 ∧ j1 ≠ j2 ∧ π i1 = j1 ∧ π i2 = j2) :=
          fun _ h => hij ⟨h.1, h.2.1⟩
        simp [hij, this]
    simp_rw [hcount, ← Finset.mul_sum]
    congr 1
    have hinc :
        (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
          if i1 ≠ i2 ∧ j1 ≠ j2 then a i1 j1 * a i2 j2 else 0) =
        (A.card : Int) ^ 2 + (A.card : Int) - ∑ i : Fin n, (rsum i) ^ 2 -
          ∑ j : Fin n, (csum j) ^ 2 := by
      have hterm : ∀ i1 i2 j1 j2 : Fin n,
          (if i1 ≠ i2 ∧ j1 ≠ j2 then a i1 j1 * a i2 j2 else 0) =
          a i1 j1 * a i2 j2 -
          (if i1 = i2 then a i1 j1 * a i2 j2 else 0) -
          (if j1 = j2 then a i1 j1 * a i2 j2 else 0) +
          (if i1 = i2 ∧ j1 = j2 then a i1 j1 * a i2 j2 else 0) := by
        intro i1 i2 j1 j2
        by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2 <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n, a i1 j1 * a i2 j2) =
          (A.card : Int) ^ 2 := by
        have : ∀ i1 i2 : Fin n,
            (∑ j1 : Fin n, ∑ j2 : Fin n, a i1 j1 * a i2 j2) = rsum i1 * rsum i2 := by
          intro i1 i2
          dsimp only [rsum]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, hMr, sq]
      have hT2 : (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
          if i1 = i2 then a i1 j1 * a i2 j2 else 0) = ∑ i : Fin n, (rsum i) ^ 2 := by
        refine Finset.sum_congr rfl fun i1 _ => ?_
        have h1 : (∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
            if i1 = i2 then a i1 j1 * a i2 j2 else 0) =
            ∑ i2 : Fin n, if i1 = i2 then (rsum i1) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i2 _ => ?_
          by_cases he : i1 = i2
          · subst he
            dsimp only [rsum]
            simp only [↓reduceIte]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
          · simp [he]
        rw [h1]; simp
      have hT3 : (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
          if j1 = j2 then a i1 j1 * a i2 j2 else 0) = ∑ j : Fin n, (csum j) ^ 2 := by
        have h1 : ∀ i1 i2 : Fin n,
            (∑ j1 : Fin n, ∑ j2 : Fin n, if j1 = j2 then a i1 j1 * a i2 j2 else 0) =
            ∑ j1 : Fin n, a i1 j1 * a i2 j1 := by
          intro i1 i2
          refine Finset.sum_congr rfl fun j1 _ => by simp
        simp_rw [h1]
        calc (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, a i1 j1 * a i2 j1)
            = ∑ i1 : Fin n, ∑ j1 : Fin n, ∑ i2 : Fin n, a i1 j1 * a i2 j1 :=
              Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
          _ = ∑ j1 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n, a i1 j1 * a i2 j1 := Finset.sum_comm
          _ = ∑ j1 : Fin n, (csum j1) ^ 2 := by
              refine Finset.sum_congr rfl fun j1 _ => ?_
              dsimp only [csum]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hT4 : (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
          if i1 = i2 ∧ j1 = j2 then a i1 j1 * a i2 j2 else 0) = (A.card : Int) := by
        rw [hM]
        refine Finset.sum_congr rfl fun i1 _ => ?_
        have h1 : (∑ i2 : Fin n, ∑ j1 : Fin n, ∑ j2 : Fin n,
            if i1 = i2 ∧ j1 = j2 then a i1 j1 * a i2 j2 else 0) =
            ∑ i2 : Fin n, if i1 = i2 then ∑ j1 : Fin n, a i1 j1 else 0 := by
          refine Finset.sum_congr rfl fun i2 _ => ?_
          by_cases he : i1 = i2
          · subst he
            simp only [true_and]
            refine Finset.sum_congr rfl fun j1 _ => ?_
            have hsqa : a i1 j1 * a i1 j1 = a i1 j1 := by dsimp only [a]; split_ifs <;> simp
            simp [hsqa]
          · simp [he]
        rw [h1]; simp
      rw [hT1, hT2, hT3, hT4]
      ring
    exact hinc
  have hcr : (A.card : Int) ^ 2 ≤ (n : Int) * ∑ i : Fin n, (rsum i) ^ 2 := by
    rw [← hMr]; exact cauchy_int rsum
  have hcc : (A.card : Int) ^ 2 ≤ (n : Int) * ∑ j : Fin n, (csum j) ^ 2 := by
    rw [← hMc]; exact cauchy_int csum
  have hfac1 : (n.factorial : Int) = (n : Int) * ((n - 1).factorial : Int) := by
    have h : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast h
  have hfac2 : (n.factorial : Int) = (n : Int) * ((n : Int) - 1) * ((n - 2).factorial : Int) := by
    have h : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have h1 : n = (n - 2) + 2 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      have h2 : n - 1 = (n - 2) + 1 := by omega
      rw [← h1, ← h2]
      ring
    have hn1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [← hn1]
    exact_mod_cast h
  have hsum2_le : (n : Int) ^ 2 * ((n : Int) - 1) * ∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) ^ 2 ≤
      (n.factorial : Int) * ((n : Int) ^ 2 * (A.card : Int) + ((n : Int) - 2) * (A.card : Int) ^ 2) := by
    rw [hsum2]
    have hfac2_nn : (0 : Int) ≤ ((n - 2).factorial : Int) := by positivity
    have hstep1 :
        (n : Int) ^ 2 * ((n : Int) - 1) *
          (((n - 1).factorial : Int) * (A.card : Int) +
            ((n - 2).factorial : Int) *
              ((A.card : Int) ^ 2 + (A.card : Int) - ∑ i : Fin n, (rsum i) ^ 2 -
                ∑ j : Fin n, (csum j) ^ 2)) =
        (n.factorial : Int) *
          ((n : Int) * ((n : Int) - 1) * (A.card : Int) +
            (n : Int) * ((A.card : Int) ^ 2 + (A.card : Int)) -
            (n : Int) * ∑ i : Fin n, (rsum i) ^ 2 -
            (n : Int) * ∑ j : Fin n, (csum j) ^ 2) := by
      rw [hfac1]
      have hfac12 : ((n - 1).factorial : Int) = ((n : Int) - 1) * ((n - 2).factorial : Int) := by
        have h : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
          have h1 : n - 1 = (n - 2) + 1 := by omega
          conv_lhs => rw [h1, Nat.factorial_succ]
          rw [← h1]
        have hn1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        rw [← hn1]
        exact_mod_cast h
      rw [hfac12]
      ring
    rw [hstep1]
    have hfac_nn : (0 : Int) ≤ (n.factorial : Int) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    linarith
  have hexp_var :
      ∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 =
      4 * (∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) ^ 2) -
      4 * (n : Int) * (∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int)) +
      (n : Int) ^ 2 * (n.factorial : Int) := by
    have h1 : ∀ π : Equiv.Perm (Fin n),
        (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 =
        4 * (hitsOf A π : Int) ^ 2 - 4 * (n : Int) * (hitsOf A π : Int) + (n : Int) ^ 2 := by
      intro π; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp_var, hsum1]
  have hident :
      (n : Int) ^ 2 * ((n : Int) - 1) *
        (4 * (∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) ^ 2) -
          4 * (n : Int) * (((n - 1).factorial : Int) * (A.card : Int)) +
          (n : Int) ^ 2 * (n.factorial : Int)) =
      4 * ((n : Int) ^ 2 * ((n : Int) - 1) * ∑ π : Equiv.Perm (Fin n), (hitsOf A π : Int) ^ 2) -
      4 * (n.factorial : Int) * (n : Int) ^ 2 * ((n : Int) - 1) * (A.card : Int) +
      (n.factorial : Int) * (n : Int) ^ 4 * ((n : Int) - 1) := by
    rw [hfac1]; ring
  rw [hident]
  have hgoal_eq :
      (n.factorial : Int) *
        ((n : Int) ^ 4 + ((n : Int) - 2) * ((n : Int) ^ 2 - 2 * (A.card : Int)) ^ 2) =
      4 * ((n.factorial : Int) * ((n : Int) ^ 2 * (A.card : Int) + ((n : Int) - 2) * (A.card : Int) ^ 2)) -
      4 * (n.factorial : Int) * (n : Int) ^ 2 * ((n : Int) - 1) * (A.card : Int) +
      (n.factorial : Int) * (n : Int) ^ 4 * ((n : Int) - 1) := by ring
  rw [hgoal_eq]
  linarith

private lemma binom_even_bound (m : Nat) :
    ∀ d : Nat, d ≤ m →
      ((m : Int) + 1) * ((2 * m).choose (m + d) : Int) +
        (d : Int) ^ 2 * ((2 * m).choose m : Int) ≥
      ((m : Int) + 1) * ((2 * m).choose m : Int) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hdm
    by_cases hbig : m + 1 ≤ (d + 1) ^ 2
    · have hc1 : (0 : Int) ≤ ((2 * m).choose (m + (d + 1)) : Int) := by positivity
      have hc2 : (0 : Int) ≤ ((2 * m).choose m : Int) := by positivity
      have hbigZ : ((m : Int) + 1) ≤ ((d : Int) + 1) ^ 2 := by exact_mod_cast hbig
      have h1 : ((m : Int) + 1) * ((2 * m).choose m : Int) ≤
          ((d : Int) + 1) ^ 2 * ((2 * m).choose m : Int) :=
        mul_le_mul_of_nonneg_right hbigZ hc2
      have h2 : (0 : Int) ≤ ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) := by positivity
      push_cast
      linarith
    · have hih := ih (Nat.le_of_succ_le hdm)
      have hstep_nat : (2 * m).choose (m + d + 1) * (m + d + 1) =
          (2 * m).choose (m + d) * (m - d) := by
        have h := Nat.choose_succ_right_eq (2 * m) (m + d)
        have hsub : 2 * m - (m + d) = m - d := by omega
        rw [hsub] at h
        exact h
      have hstep : ((2 * m).choose (m + (d + 1)) : Int) * ((m : Int) + (d : Int) + 1) =
          ((2 * m).choose (m + d) : Int) * ((m : Int) - (d : Int)) := by
        have hmd : ((m - d : Nat) : Int) = (m : Int) - (d : Int) := by omega
        have h1 : m + (d + 1) = m + d + 1 := by omega
        rw [h1, ← hmd]
        exact_mod_cast hstep_nat
      have hpos : (0 : Int) < (m : Int) + (d : Int) + 1 := by positivity
      have hmd_nn : (0 : Int) ≤ (m : Int) - (d : Int) := by omega
      have hcm_nn : (0 : Int) ≤ ((2 * m).choose m : Int) := by positivity
      have hmul : ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) *
            ((m : Int) + (d : Int) + 1) ≥
          ((m : Int) - (d : Int)) * (((m : Int) + 1 - (d : Int) ^ 2) * ((2 * m).choose m : Int)) := by
        have hlhs : ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) *
              ((m : Int) + (d : Int) + 1) =
            ((m : Int) - (d : Int)) * (((m : Int) + 1) * ((2 * m).choose (m + d) : Int)) := by
          calc ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) *
                ((m : Int) + (d : Int) + 1)
              = ((m : Int) + 1) * (((2 * m).choose (m + (d + 1)) : Int) *
                ((m : Int) + (d : Int) + 1)) := by ring
            _ = ((m : Int) + 1) * (((2 * m).choose (m + d) : Int) * ((m : Int) - (d : Int))) := by
                rw [hstep]
            _ = ((m : Int) - (d : Int)) * (((m : Int) + 1) * ((2 * m).choose (m + d) : Int)) := by
                ring
        rw [hlhs]
        refine mul_le_mul_of_nonneg_left ?_ hmd_nn
        linarith
      have hpoly : ((m : Int) + (d : Int) + 1) * ((m : Int) + 1 - ((d : Int) + 1) ^ 2) ≤
          ((m : Int) - (d : Int)) * ((m : Int) + 1 - (d : Int) ^ 2) := by
        have hd_nn : (0 : Int) ≤ (d : Int) := by positivity
        nlinarith [sq_nonneg (d : Int)]
      have hmul2 : ((m : Int) + (d : Int) + 1) *
            (((m : Int) + 1 - ((d : Int) + 1) ^ 2) * ((2 * m).choose m : Int)) ≤
          ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) * ((m : Int) + (d : Int) + 1) := by
        calc ((m : Int) + (d : Int) + 1) *
              (((m : Int) + 1 - ((d : Int) + 1) ^ 2) * ((2 * m).choose m : Int))
            = (((m : Int) + (d : Int) + 1) * ((m : Int) + 1 - ((d : Int) + 1) ^ 2)) *
              ((2 * m).choose m : Int) := by ring
          _ ≤ (((m : Int) - (d : Int)) * ((m : Int) + 1 - (d : Int) ^ 2)) *
              ((2 * m).choose m : Int) := mul_le_mul_of_nonneg_right hpoly hcm_nn
          _ = ((m : Int) - (d : Int)) * (((m : Int) + 1 - (d : Int) ^ 2) *
              ((2 * m).choose m : Int)) := by ring
          _ ≤ _ := hmul
      have hfinal : ((m : Int) + 1 - ((d : Int) + 1) ^ 2) * ((2 * m).choose m : Int) ≤
          ((m : Int) + 1) * ((2 * m).choose (m + (d + 1)) : Int) := by
        nlinarith
      push_cast
      linarith

private lemma binom_even_all (m t : Nat) (ht : t ≤ 2 * m) :
    4 * ((m : Int) + 1) * ((2 * m).choose t : Int) +
      (2 * (t : Int) - 2 * (m : Int)) ^ 2 * ((2 * m).choose m : Int) ≥
    4 * ((m : Int) + 1) * ((2 * m).choose m : Int) := by
  by_cases htm : m ≤ t
  · let d := t - m
    have hd : d ≤ m := by omega
    have hteq : t = m + d := by omega
    have hb := binom_even_bound m d hd
    have hdiff : (2 * (t : Int) - 2 * (m : Int)) ^ 2 = 4 * (d : Int) ^ 2 := by
      have : (t : Int) - (m : Int) = (d : Int) := by omega
      nlinarith
    rw [hteq]
    rw [← hteq, hdiff]
    rw [hteq]
    linarith
  · let d := m - t
    have hd : d ≤ m := by omega
    have hsym : (2 * m).choose t = (2 * m).choose (m + d) := by
      have h1 : 2 * m - t = m + d := by omega
      rw [← h1, Nat.choose_symm ht]
    have hb := binom_even_bound m d hd
    have hdiff : (2 * (t : Int) - 2 * (m : Int)) ^ 2 = 4 * (d : Int) ^ 2 := by
      have : (m : Int) - (t : Int) = (d : Int) := by omega
      nlinarith
    rw [hsym, hdiff]
    linarith

private lemma binom_odd_bound (m : Nat) :
    ∀ d : Nat, d ≤ m →
      ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + d) : Int) +
        (d : Int) * ((d : Int) + 1) * ((2 * m + 1).choose m : Int) ≥
      ((m : Int) + 2) * ((2 * m + 1).choose m : Int) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have h1 := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
      have h2 : 2 * m + 1 - (m + 1) = m := by omega
      rw [h2] at h1
      exact h1.symm
    simp [hsym]
  | succ d ih =>
    intro hdm
    by_cases hbig : m + 2 ≤ (d + 1) * (d + 2)
    · have hc1 : (0 : Int) ≤ ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) := by positivity
      have hc2 : (0 : Int) ≤ ((2 * m + 1).choose m : Int) := by positivity
      have hbigZ : ((m : Int) + 2) ≤ ((d : Int) + 1) * ((d : Int) + 2) := by exact_mod_cast hbig
      have h1 : ((m : Int) + 2) * ((2 * m + 1).choose m : Int) ≤
          ((d : Int) + 1) * ((d : Int) + 2) * ((2 * m + 1).choose m : Int) :=
        mul_le_mul_of_nonneg_right hbigZ hc2
      have h2 : (0 : Int) ≤ ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) := by
        positivity
      push_cast
      linarith
    · have hih := ih (Nat.le_of_succ_le hdm)
      have hstep_nat : (2 * m + 1).choose (m + 1 + d + 1) * (m + d + 2) =
          (2 * m + 1).choose (m + 1 + d) * (m - d) := by
        have h := Nat.choose_succ_right_eq (2 * m + 1) (m + 1 + d)
        have h1 : m + 1 + d + 1 = m + d + 2 := by omega
        have h2 : 2 * m + 1 - (m + 1 + d) = m - d := by omega
        rw [h2] at h
        rw [← h1]
        exact h
      have hstep : ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) * ((m : Int) + (d : Int) + 2) =
          ((2 * m + 1).choose (m + 1 + d) : Int) * ((m : Int) - (d : Int)) := by
        have hmd : ((m - d : Nat) : Int) = (m : Int) - (d : Int) := by omega
        have h1 : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
        rw [h1, ← hmd]
        exact_mod_cast hstep_nat
      have hpos : (0 : Int) < (m : Int) + (d : Int) + 2 := by positivity
      have hmd_nn : (0 : Int) ≤ (m : Int) - (d : Int) := by omega
      have hcm_nn : (0 : Int) ≤ ((2 * m + 1).choose m : Int) := by positivity
      have hmul : ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) *
            ((m : Int) + (d : Int) + 2) ≥
          ((m : Int) - (d : Int)) *
            (((m : Int) + 2 - (d : Int) * ((d : Int) + 1)) * ((2 * m + 1).choose m : Int)) := by
        have hlhs : ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) *
              ((m : Int) + (d : Int) + 2) =
            ((m : Int) - (d : Int)) *
              (((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + d) : Int)) := by
          calc ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) *
                ((m : Int) + (d : Int) + 2)
              = ((m : Int) + 2) * (((2 * m + 1).choose (m + 1 + (d + 1)) : Int) *
                ((m : Int) + (d : Int) + 2)) := by ring
            _ = ((m : Int) + 2) * (((2 * m + 1).choose (m + 1 + d) : Int) *
                ((m : Int) - (d : Int))) := by rw [hstep]
            _ = ((m : Int) - (d : Int)) *
                (((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + d) : Int)) := by ring
        rw [hlhs]
        refine mul_le_mul_of_nonneg_left ?_ hmd_nn
        linarith
      have hpoly :
          ((m : Int) + (d : Int) + 2) * ((m : Int) + 2 - ((d : Int) + 1) * ((d : Int) + 2)) ≤
          ((m : Int) - (d : Int)) * ((m : Int) + 2 - (d : Int) * ((d : Int) + 1)) := by
        have hd_nn : (0 : Int) ≤ (d : Int) := by positivity
        nlinarith [sq_nonneg (d : Int)]
      have hmul2 : ((m : Int) + (d : Int) + 2) *
            (((m : Int) + 2 - ((d : Int) + 1) * ((d : Int) + 2)) * ((2 * m + 1).choose m : Int)) ≤
          ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) *
            ((m : Int) + (d : Int) + 2) := by
        calc ((m : Int) + (d : Int) + 2) *
              (((m : Int) + 2 - ((d : Int) + 1) * ((d : Int) + 2)) * ((2 * m + 1).choose m : Int))
            = (((m : Int) + (d : Int) + 2) * ((m : Int) + 2 - ((d : Int) + 1) * ((d : Int) + 2))) *
              ((2 * m + 1).choose m : Int) := by ring
          _ ≤ (((m : Int) - (d : Int)) * ((m : Int) + 2 - (d : Int) * ((d : Int) + 1))) *
              ((2 * m + 1).choose m : Int) := mul_le_mul_of_nonneg_right hpoly hcm_nn
          _ = ((m : Int) - (d : Int)) *
              (((m : Int) + 2 - (d : Int) * ((d : Int) + 1)) * ((2 * m + 1).choose m : Int)) := by
              ring
          _ ≤ _ := hmul
      have hfinal : ((m : Int) + 2 - ((d : Int) + 1) * ((d : Int) + 2)) *
            ((2 * m + 1).choose m : Int) ≤
          ((m : Int) + 2) * ((2 * m + 1).choose (m + 1 + (d + 1)) : Int) := by
        nlinarith
      push_cast
      linarith

private lemma binom_odd_all (m t : Nat) (ht : t ≤ 2 * m + 1) :
    4 * ((m : Int) + 2) * ((2 * m + 1).choose t : Int) +
      ((2 * (t : Int) - (2 * (m : Int) + 1)) ^ 2 - 1) * ((2 * m + 1).choose m : Int) ≥
    4 * ((m : Int) + 2) * ((2 * m + 1).choose m : Int) := by
  by_cases htm : m + 1 ≤ t
  · let d := t - (m + 1)
    have hd : d ≤ m := by omega
    have hteq : t = m + 1 + d := by omega
    have hb := binom_odd_bound m d hd
    have hdiff : (2 * (t : Int) - (2 * (m : Int) + 1)) ^ 2 - 1 = 4 * (d : Int) * ((d : Int) + 1) := by
      have : (t : Int) = (m : Int) + 1 + (d : Int) := by omega
      nlinarith
    rw [hdiff, hteq]
    linarith
  · let d := m - t
    have hd : d ≤ m := by omega
    have hsym : (2 * m + 1).choose t = (2 * m + 1).choose (m + 1 + d) := by
      have h1 : 2 * m + 1 - t = m + 1 + d := by omega
      rw [← h1, Nat.choose_symm ht]
    have hb := binom_odd_bound m d hd
    have hdiff : (2 * (t : Int) - (2 * (m : Int) + 1)) ^ 2 - 1 = 4 * (d : Int) * ((d : Int) + 1) := by
      have : (m : Int) - (t : Int) = (d : Int) := by omega
      nlinarith
    rw [hsym, hdiff]
    linarith

private lemma balanced_lower_bound (n : Nat) (A : Finset (Fin n × Fin n))
    (hbal : A.card = n * n / 2 ∨ A.card = (n * n + 1) / 2) :
    n.choose (n / 2) ≤ 2 * (Finset.univ.image (sigOf A)).card := by
  let Q := (Finset.univ.image (sigOf A)).card
  have hQpos : 1 ≤ Q := by
    have hne : (Finset.univ.image (sigOf A)).Nonempty :=
      ⟨sigOf A (Equiv.refl (Fin n)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact Finset.card_pos.mpr hne
  by_cases hn2 : n < 2
  · have hch : n.choose (n / 2) = 1 := by
      interval_cases n <;> decide
    omega
  · have hn_ge : 2 ≤ n := Nat.le_of_not_lt hn2
    have hQsum : ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) ≤
        (Q : Int) * (n.factorial : Int) := by
      exact_mod_cast sum_choose_hits_le A
    have hvar := variance_bound_int hn_ge A
    have hfac_pos : (0 : Int) < (n.factorial : Int) := by exact_mod_cast Nat.factorial_pos n
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hndiv : n / 2 = m := by omega
      have hn2m : n = 2 * m := by omega
      have hM : 2 * (A.card : Int) = (n : Int) ^ 2 := by
        have hnn : n * n = 2 * (2 * m * m) := by rw [hn2m]; ring
        have hcard : A.card = 2 * m * m := by
          rcases hbal with h | h <;> omega
        have : (n : Int) = 2 * (m : Int) := by exact_mod_cast hn2m
        have : (A.card : Int) = 2 * (m : Int) * (m : Int) := by exact_mod_cast hcard
        nlinarith
      have hvar_even : (n : Int) ^ 2 * ((n : Int) - 1) *
          ∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 ≤
          (n.factorial : Int) * (n : Int) ^ 4 := by
        have hzero : (n : Int) ^ 2 - 2 * (A.card : Int) = 0 := by linarith
        rw [hzero] at hvar
        simpa using hvar
      have hsum_bin :
          4 * ((m : Int) + 1) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) +
            (∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) *
              (n.choose m : Int) ≥
          4 * ((m : Int) + 1) * (n.factorial : Int) * (n.choose m : Int) := by
        have hpt : ∀ π : Equiv.Perm (Fin n),
            4 * ((m : Int) + 1) * (n.choose (hitsOf A π) : Int) +
              (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 * (n.choose m : Int) ≥
            4 * ((m : Int) + 1) * (n.choose m : Int) := by
          intro π
          have htle : hitsOf A π ≤ 2 * m := by
            unfold hitsOf
            have := Finset.card_le_univ (Finset.univ.filter (fun i => (i, π i) ∈ A))
            simp only [Fintype.card_fin] at this
            omega
          have hb := binom_even_all m (hitsOf A π) htle
          have hnZ : (n : Int) = 2 * (m : Int) := by exact_mod_cast hn2m
          have hc1 : n.choose (hitsOf A π) = (2 * m).choose (hitsOf A π) :=
            congrArg (fun x => x.choose (hitsOf A π)) hn2m
          have hc2 : n.choose m = (2 * m).choose m := congrArg (fun x => x.choose m) hn2m
          rw [hc1, hc2, hnZ]
          exact hb
        have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
          (fun π _ => hpt π)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul] at htot
        linarith
      have hn_pos : (0 : Int) < (n : Int) ^ 2 * ((n : Int) - 1) := by
        have : (2 : Int) ≤ (n : Int) := by exact_mod_cast hn_ge
        nlinarith only [this]
      have hcm_nn : (0 : Int) ≤ (n.choose m : Int) := by positivity
      have hcomb :
          (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 1) * (n.factorial : Int) * (n.choose m : Int)) ≤
          (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 1) * ((Q : Int) * (n.factorial : Int))) +
          ((n.factorial : Int) * (n : Int) ^ 4) * (n.choose m : Int) := by
        have h1 : (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 1) * (n.factorial : Int) * (n.choose m : Int)) ≤
            (n : Int) ^ 2 * ((n : Int) - 1) *
              (4 * ((m : Int) + 1) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) +
                (∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) *
                  (n.choose m : Int)) :=
          mul_le_mul_of_nonneg_left hsum_bin (le_of_lt hn_pos)
        have h2 : (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 1) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int)) ≤
            (n : Int) ^ 2 * ((n : Int) - 1) *
              (4 * ((m : Int) + 1) * ((Q : Int) * (n.factorial : Int))) := by
          have hc : (0 : Int) ≤ (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1)) := by
            have : (0 : Int) ≤ (m : Int) := by positivity
            nlinarith only [hn_pos, this]
          calc (n : Int) ^ 2 * ((n : Int) - 1) *
                (4 * ((m : Int) + 1) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int))
              = ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1))) *
                ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) := by ring
            _ ≤ ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1))) *
                ((Q : Int) * (n.factorial : Int)) := mul_le_mul_of_nonneg_left hQsum hc
            _ = _ := by ring
        have h3 : (n : Int) ^ 2 * ((n : Int) - 1) *
            ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) *
              (n.choose m : Int)) ≤
            ((n.factorial : Int) * (n : Int) ^ 4) * (n.choose m : Int) := by
          calc (n : Int) ^ 2 * ((n : Int) - 1) *
                ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) *
                  (n.choose m : Int))
              = ((n : Int) ^ 2 * ((n : Int) - 1) *
                  ∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) *
                (n.choose m : Int) := by ring
            _ ≤ ((n.factorial : Int) * (n : Int) ^ 4) * (n.choose m : Int) :=
                mul_le_mul_of_nonneg_right hvar_even hcm_nn
        linarith only [h1, h2, h3]
      have hcancel :
          (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1) * (n.choose m : Int)) ≤
          (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1) * (Q : Int)) +
          (n : Int) ^ 4 * (n.choose m : Int) := by
        have hfac_rw :
            (n.factorial : Int) *
              ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1) * (n.choose m : Int))) ≤
            (n.factorial : Int) *
              ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 1) * (Q : Int)) +
                (n : Int) ^ 4 * (n.choose m : Int)) := by linarith only [hcomb]
        exact le_of_mul_le_mul_left hfac_rw hfac_pos
      have hnZ : (n : Int) = 2 * (m : Int) := by exact_mod_cast hn2m
      have hmZ : (1 : Int) ≤ (m : Int) := by exact_mod_cast hm1
      have hfinal_int : (n.choose m : Int) ≤ 2 * (Q : Int) := by
        rw [hnZ] at hcancel
        have hdiv : (0 : Int) < 8 * (m : Int) ^ 2 * (2 * (m : Int) - 1) * ((m : Int) + 1) := by
          have h1 : (0 : Int) < (m : Int) := by omega
          have h2 : (0 : Int) < 2 * (m : Int) - 1 := by omega
          have h3 : (0 : Int) < (m : Int) + 1 := by omega
          positivity
        have hpoly :
            (8 * (m : Int) ^ 2 * (2 * (m : Int) - 1) * ((m : Int) + 1)) * (n.choose m : Int) ≤
            (8 * (m : Int) ^ 2 * (2 * (m : Int) - 1) * ((m : Int) + 1)) * (2 * (Q : Int)) := by
          have hextra : (0 : Int) ≤ 8 * (m : Int) ^ 2 * ((m : Int) - 1) * (n.choose m : Int) := by
            have h1 : (0 : Int) ≤ (m : Int) - 1 := by omega
            have : (0 : Int) ≤ 8 * (m : Int) ^ 2 * ((m : Int) - 1) := by positivity
            exact mul_nonneg this hcm_nn
          have hid :
              (2 * (m : Int)) ^ 2 * (2 * (m : Int) - 1) * (4 * ((m : Int) + 1) * (n.choose m : Int)) -
                (2 * (m : Int)) ^ 4 * (n.choose m : Int) =
              (8 * (m : Int) ^ 2 * (2 * (m : Int) - 1) * ((m : Int) + 1)) * (n.choose m : Int) +
                8 * (m : Int) ^ 2 * ((m : Int) - 1) * (n.choose m : Int) := by ring
          have hid2 :
              (2 * (m : Int)) ^ 2 * (2 * (m : Int) - 1) * (4 * ((m : Int) + 1) * (Q : Int)) =
              (8 * (m : Int) ^ 2 * (2 * (m : Int) - 1) * ((m : Int) + 1)) * (2 * (Q : Int)) := by
            ring
          linarith only [hcancel, hextra, hid, hid2]
        exact le_of_mul_le_mul_left hpoly hdiv
      rw [hndiv]
      exact_mod_cast hfinal_int
    · have hm1 : 1 ≤ m := by omega
      have hndiv : n / 2 = m := by omega
      have hM : ((n : Int) ^ 2 - 2 * (A.card : Int)) ^ 2 = 1 := by
        have hnn : n * n = 2 * (2 * m * m + 2 * m) + 1 := by rw [hm]; ring
        have hcard : A.card = 2 * m * m + 2 * m ∨ A.card = 2 * m * m + 2 * m + 1 := by
          rcases hbal with h | h
          · left; omega
          · right; omega
        have hnZ : (n : Int) = 2 * (m : Int) + 1 := by exact_mod_cast hm
        rcases hcard with hc | hc
        · have hcZ : (A.card : Int) = 2 * (m : Int) * (m : Int) + 2 * (m : Int) := by
            exact_mod_cast hc
          rw [hnZ, hcZ]; ring
        · have hcZ : (A.card : Int) = 2 * (m : Int) * (m : Int) + 2 * (m : Int) + 1 := by
            exact_mod_cast hc
          rw [hnZ, hcZ]; ring
      have hvar_odd : (n : Int) ^ 2 * ((n : Int) - 1) *
          ∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2 ≤
          (n.factorial : Int) * ((n : Int) ^ 4 + (n : Int) - 2) := by
        rw [hM, mul_one] at hvar
        linarith only [hvar]
      have hsum_bin :
          4 * ((m : Int) + 2) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) +
            ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
              (n.factorial : Int)) * (n.choose m : Int) ≥
          4 * ((m : Int) + 2) * (n.factorial : Int) * (n.choose m : Int) := by
        have hpt : ∀ π : Equiv.Perm (Fin n),
            4 * ((m : Int) + 2) * (n.choose (hitsOf A π) : Int) +
              ((2 * (hitsOf A π : Int) - (n : Int)) ^ 2 - 1) * (n.choose m : Int) ≥
            4 * ((m : Int) + 2) * (n.choose m : Int) := by
          intro π
          have htle : hitsOf A π ≤ 2 * m + 1 := by
            unfold hitsOf
            have := Finset.card_le_univ (Finset.univ.filter (fun i => (i, π i) ∈ A))
            simp only [Fintype.card_fin] at this
            omega
          have hb := binom_odd_all m (hitsOf A π) htle
          have hnZ : (n : Int) = 2 * (m : Int) + 1 := by exact_mod_cast hm
          have hc1 : n.choose (hitsOf A π) = (2 * m + 1).choose (hitsOf A π) :=
            congrArg (fun x => x.choose (hitsOf A π)) hm
          have hc2 : n.choose m = (2 * m + 1).choose m := congrArg (fun x => x.choose m) hm
          rw [hc1, hc2, hnZ]
          exact hb
        have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
          (fun π _ => hpt π)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at htot
        linarith only [htot]
      have hn_pos : (0 : Int) < (n : Int) ^ 2 * ((n : Int) - 1) := by
        have : (2 : Int) ≤ (n : Int) := by exact_mod_cast hn_ge
        nlinarith only [this]
      have hcm_nn : (0 : Int) ≤ (n.choose m : Int) := by positivity
      have hcomb :
          (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 2) * (n.factorial : Int) * (n.choose m : Int)) ≤
          (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 2) * ((Q : Int) * (n.factorial : Int))) +
          ((n.factorial : Int) * ((n : Int) ^ 4 + (n : Int) - 2) -
            (n : Int) ^ 2 * ((n : Int) - 1) * (n.factorial : Int)) * (n.choose m : Int) := by
        have h1 : (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 2) * (n.factorial : Int) * (n.choose m : Int)) ≤
            (n : Int) ^ 2 * ((n : Int) - 1) *
              (4 * ((m : Int) + 2) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) +
                ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
                  (n.factorial : Int)) * (n.choose m : Int)) :=
          mul_le_mul_of_nonneg_left hsum_bin (le_of_lt hn_pos)
        have h2 : (n : Int) ^ 2 * ((n : Int) - 1) *
            (4 * ((m : Int) + 2) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int)) ≤
            (n : Int) ^ 2 * ((n : Int) - 1) *
              (4 * ((m : Int) + 2) * ((Q : Int) * (n.factorial : Int))) := by
          have hc : (0 : Int) ≤ (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2)) := by
            have : (0 : Int) ≤ (m : Int) := by positivity
            nlinarith only [hn_pos, this]
          calc (n : Int) ^ 2 * ((n : Int) - 1) *
                (4 * ((m : Int) + 2) * ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int))
              = ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2))) *
                ∑ π : Equiv.Perm (Fin n), (n.choose (hitsOf A π) : Int) := by ring
            _ ≤ ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2))) *
                ((Q : Int) * (n.factorial : Int)) := mul_le_mul_of_nonneg_left hQsum hc
            _ = _ := by ring
        have h3 : (n : Int) ^ 2 * ((n : Int) - 1) *
            (((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
              (n.factorial : Int)) * (n.choose m : Int)) ≤
            ((n.factorial : Int) * ((n : Int) ^ 4 + (n : Int) - 2) -
              (n : Int) ^ 2 * ((n : Int) - 1) * (n.factorial : Int)) * (n.choose m : Int) := by
          have hsub :
              (n : Int) ^ 2 * ((n : Int) - 1) *
                ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
                  (n.factorial : Int)) ≤
              (n.factorial : Int) * ((n : Int) ^ 4 + (n : Int) - 2) -
                (n : Int) ^ 2 * ((n : Int) - 1) * (n.factorial : Int) := by linarith only [hvar_odd]
          calc (n : Int) ^ 2 * ((n : Int) - 1) *
                (((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
                  (n.factorial : Int)) * (n.choose m : Int))
              = ((n : Int) ^ 2 * ((n : Int) - 1) *
                  ((∑ π : Equiv.Perm (Fin n), (2 * (hitsOf A π : Int) - (n : Int)) ^ 2) -
                    (n.factorial : Int))) * (n.choose m : Int) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hsub hcm_nn
        linarith only [h1, h2, h3]
      have hcancel :
          (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2) * (n.choose m : Int)) ≤
          (n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2) * (Q : Int)) +
          (((n : Int) ^ 4 + (n : Int) - 2) - (n : Int) ^ 2 * ((n : Int) - 1)) * (n.choose m : Int) := by
        have hfac_rw :
            (n.factorial : Int) *
              ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2) * (n.choose m : Int))) ≤
            (n.factorial : Int) *
              ((n : Int) ^ 2 * ((n : Int) - 1) * (4 * ((m : Int) + 2) * (Q : Int)) +
                (((n : Int) ^ 4 + (n : Int) - 2) - (n : Int) ^ 2 * ((n : Int) - 1)) *
                  (n.choose m : Int)) := by linarith only [hcomb]
        exact le_of_mul_le_mul_left hfac_rw hfac_pos
      have hnZ : (n : Int) = 2 * (m : Int) + 1 := by exact_mod_cast hm
      have hn3 : (3 : Int) ≤ (n : Int) := by omega
      have hfinal_int : (n.choose m : Int) ≤ 2 * (Q : Int) := by
        have hdiv : (0 : Int) < (n : Int) ^ 2 * ((n : Int) - 1) * ((n : Int) + 3) := by
          have h1 : (0 : Int) < (n : Int) := by omega
          have h2 : (0 : Int) < (n : Int) - 1 := by omega
          have h3 : (0 : Int) < (n : Int) + 3 := by omega
          positivity
        have hpoly :
            ((n : Int) ^ 2 * ((n : Int) - 1) * ((n : Int) + 3)) * (n.choose m : Int) ≤
            ((n : Int) ^ 2 * ((n : Int) - 1) * ((n : Int) + 3)) * (2 * (Q : Int)) := by
          have hextra : (0 : Int) ≤
              (3 * (n : Int) ^ 3 - 4 * (n : Int) ^ 2 - (n : Int) + 2) * (n.choose m : Int) := by
            have h3 : (0 : Int) ≤ 3 * (n : Int) ^ 3 - 4 * (n : Int) ^ 2 - (n : Int) + 2 := by
              have hfac3 : 3 * (n : Int) ^ 3 - 4 * (n : Int) ^ 2 - (n : Int) + 2 =
                  ((n : Int) - 2) * (3 * (n : Int) ^ 2 + 2 * (n : Int) + 3) + 8 := by ring
              have ha : (0 : Int) ≤ (n : Int) - 2 := by omega
              have hb : (0 : Int) ≤ 3 * (n : Int) ^ 2 + 2 * (n : Int) + 3 := by positivity
              rw [hfac3]
              have := mul_nonneg ha hb
              linarith only [this]
            exact mul_nonneg h3 hcm_nn
          have h4m : 4 * ((m : Int) + 2) = 2 * ((n : Int) + 3) := by omega
          rw [h4m] at hcancel
          have hid :
              (n : Int) ^ 2 * ((n : Int) - 1) * (2 * ((n : Int) + 3) * (n.choose m : Int)) -
                (((n : Int) ^ 4 + (n : Int) - 2) - (n : Int) ^ 2 * ((n : Int) - 1)) *
                  (n.choose m : Int) =
              ((n : Int) ^ 2 * ((n : Int) - 1) * ((n : Int) + 3)) * (n.choose m : Int) +
                (3 * (n : Int) ^ 3 - 4 * (n : Int) ^ 2 - (n : Int) + 2) * (n.choose m : Int) := by
            ring
          have hid2 :
              (n : Int) ^ 2 * ((n : Int) - 1) * (2 * ((n : Int) + 3) * (Q : Int)) =
              ((n : Int) ^ 2 * ((n : Int) - 1) * ((n : Int) + 3)) * (2 * (Q : Int)) := by ring
          linarith only [hcancel, hextra, hid, hid2]
        exact le_of_mul_le_mul_left hpoly hdiv
      rw [hndiv]
      exact_mod_cast hfinal_int

theorem main_thm (n : Nat) (A : Finset (Fin n × Fin n)) :
    (∀ s, coverOf A s ↔ (Finset.univ.image (sigOf A)).card ≤ s) ∧
    ((A.card = n * n / 2 ∨ A.card = (n * n + 1) / 2) →
      n.choose (n / 2) ≤ 2 * (Finset.univ.image (sigOf A)).card) :=
  ⟨fun s => ⟨le_of_cover A s, cover_of_ge A s⟩, balanced_lower_bound n A⟩

def stdMem {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable ((i, π i) ∈ A) := inferInstance

def stdEqF (n : Nat) : DecidableEq (Fin n) := inferInstance

def stdEqP (n : Nat) : DecidableEq (Finset (Fin n) × Finset (Fin n)) := inferInstance

theorem bridge {n : Nat} (A : Finset (Fin n × Fin n))
    (d_mem1 : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n), Decidable ((i, π i) ∈ A))
    (d_mem2 : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n), Decidable ((i, π i) ∈ A))
    (d_eqF : DecidableEq (Fin n))
    (d_eqP : DecidableEq (Finset (Fin n) × Finset (Fin n))) :
    (∀ s : Nat,
      (∃ U V : Fin s → Finset (Fin n × Fin n) → Prop,
        ∀ x y, (∃ π : Equiv.Perm (Fin n), ∀ i,
          (i, π i) ∈ (@ite _ ((i, π i) ∈ A) (d_mem2 π i) x y)) ↔ ∃ j, U j x ∧ V j y) ↔
      (@Finset.image _ _ d_eqP
        (fun π : Equiv.Perm (Fin n) =>
          (@Finset.filter (Fin n) (fun i => (i, π i) ∈ A) (d_mem1 π) Finset.univ,
           @Finset.image (Fin n) (Fin n) d_eqF (fun i => π i)
             (@Finset.filter (Fin n) (fun i => (i, π i) ∈ A) (d_mem1 π) Finset.univ)))
        Finset.univ).card ≤ s) ∧
    ((A.card = n * n / 2 ∨ A.card = (n * n + 1) / 2) →
      n.choose (n / 2) ≤ 2 *
        (@Finset.image _ _ d_eqP
          (fun π : Equiv.Perm (Fin n) =>
            (@Finset.filter (Fin n) (fun i => (i, π i) ∈ A) (d_mem1 π) Finset.univ,
             @Finset.image (Fin n) (Fin n) d_eqF (fun i => π i)
               (@Finset.filter (Fin n) (fun i => (i, π i) ∈ A) (d_mem1 π) Finset.univ)))
          Finset.univ).card) := by
  have hd1 : d_mem1 = stdMem A := by
    funext π i; exact Subsingleton.elim _ _
  have hd2 : d_mem2 = stdMem A := by
    funext π i; exact Subsingleton.elim _ _
  have hF : d_eqF = stdEqF n := by
    funext a b; exact Subsingleton.elim _ _
  have hP : d_eqP = stdEqP n := by
    funext a b; exact Subsingleton.elim _ _
  subst hd1
  subst hd2
  subst hF
  subst hP
  exact main_thm n A

end

end PEqualNP.Outside.L_pcx_502_aux

theorem PEqualNP.Outside.L_pcx_502 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (A : Finset (Fin n × Fin n)),
  let sig := fun π : Equiv.Perm (Fin n) =>
    let I := Finset.univ.filter (fun i => (i, π i) ∈ A)
    (I, I.image (fun i => π i))
  let Q := (Finset.univ.image sig).card
  let matchable := fun x y : Finset (Fin n × Fin n) =>
    ∃ π : Equiv.Perm (Fin n), ∀ i,
      (i, π i) ∈ (if (i, π i) ∈ A then x else y)
  let cover := fun s : Nat =>
    ∃ U V : Fin s → Finset (Fin n × Fin n) → Prop,
      ∀ x y, matchable x y ↔ ∃ j, U j x ∧ V j y
  (∀ s, cover s ↔ Q ≤ s) ∧
  ((A.card = n*n/2 ∨ A.card = (n*n+1)/2) → n.choose (n/2) ≤ 2*Q) := by
  intro n A
  dsimp only
  exact PEqualNP.Outside.L_pcx_502_aux.bridge A _ _ _ _

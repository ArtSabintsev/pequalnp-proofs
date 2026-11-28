import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1585_aux

open Classical

private def edge8 (S : Finset (Fin 8)) (x y : Fin 8) : Prop :=
  x ∈ S ∨ y ∈ S

private def localPhys (S : Finset (Fin 8)) (a b : Bool) : Prop :=
  (edge8 S 0 1 ∧ edge8 S 2 3 ∧ edge8 S 4 5 ∧ edge8 S 6 7 ∧
    edge8 S 0 4 ∧ edge8 S 2 4 ∧ edge8 S 5 6) ∧
  (a = true ↔ (0 : Fin 8) ∈ S) ∧ (b = true ↔ (2 : Fin 8) ∈ S)

private lemma pair_card_ge_one (S : Finset (Fin 8)) {x y : Fin 8}
    (h : x ∈ S ∨ y ∈ S) : 1 ≤ (S ∩ ({x, y} : Finset (Fin 8))).card := by
  rcases h with hx | hy
  · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩
  · exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩

private lemma pair_card_eq_one_iff (S : Finset (Fin 8)) {x y : Fin 8} (hxy : x ≠ y)
    (h : x ∈ S ∨ y ∈ S) (hc : (S ∩ ({x, y} : Finset (Fin 8))).card = 1) :
    y ∈ S ↔ x ∉ S := by
  constructor
  · intro hy hx
    have hsub : ({x, y} : Finset (Fin 8)) ⊆ S ∩ {x, y} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hy, by simp⟩
    have h2 : 2 ≤ (S ∩ ({x, y} : Finset (Fin 8))).card := by
      calc 2 = ({x, y} : Finset (Fin 8)).card := (Finset.card_pair hxy).symm
        _ ≤ (S ∩ {x, y}).card := Finset.card_le_card hsub
    omega
  · intro hnx
    rcases h with hx | hy
    · exact absurd hx hnx
    · exact hy

private lemma fin8_partition_card (S : Finset (Fin 8)) :
    S.card =
      (S ∩ ({0, 1} : Finset (Fin 8))).card +
      (S ∩ ({2, 3} : Finset (Fin 8))).card +
      (S ∩ ({4, 5} : Finset (Fin 8))).card +
      (S ∩ ({6, 7} : Finset (Fin 8))).card := by
  have huniv :
      (({0, 1} : Finset (Fin 8)) ∪ {2, 3} ∪ {4, 5} ∪ {6, 7}) = Finset.univ := by
    ext x
    fin_cases x <;> simp
  have hd1 : Disjoint (S ∩ ({0, 1} : Finset (Fin 8))) (S ∩ {2, 3}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1.2 with rfl | rfl <;> rcases hx2.2 with h | h <;> exact absurd h (by decide)
  have hd2 : Disjoint ((S ∩ ({0, 1} : Finset (Fin 8))) ∪ (S ∩ {2, 3})) (S ∩ {4, 5}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases h1.2 with rfl | rfl <;>
      rcases hx2.2 with h | h <;> exact absurd h (by decide)
  have hd3 :
      Disjoint (((S ∩ ({0, 1} : Finset (Fin 8))) ∪ (S ∩ {2, 3})) ∪ (S ∩ {4, 5})) (S ∩ {6, 7}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with (h1 | h1) | h1 <;> rcases h1.2 with rfl | rfl <;>
      rcases hx2.2 with h | h <;> exact absurd h (by decide)
  have heq :
      S = (((S ∩ ({0, 1} : Finset (Fin 8))) ∪ (S ∩ {2, 3})) ∪ (S ∩ {4, 5})) ∪ (S ∩ {6, 7}) := by
    calc S = S ∩ Finset.univ := (Finset.inter_univ S).symm
      _ = S ∩ (({0, 1} ∪ {2, 3}) ∪ {4, 5} ∪ {6, 7}) := by rw [huniv]
      _ = (((S ∩ {0, 1}) ∪ (S ∩ {2, 3})) ∪ (S ∩ {4, 5})) ∪ (S ∩ {6, 7}) := by
            simp only [Finset.inter_union_distrib_left]
  conv_lhs => rw [heq]
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]

private lemma localPhys_card_ge (a b : Bool) (S : Finset (Fin 8)) (h : localPhys S a b) :
    4 ≤ S.card := by
  rcases h with ⟨⟨h01, h23, h45, h67, _, _, _⟩, _, _⟩
  have c01 := pair_card_ge_one S h01
  have c23 := pair_card_ge_one S h23
  have c45 := pair_card_ge_one S h45
  have c67 := pair_card_ge_one S h67
  have hp := fin8_partition_card S
  omega

private lemma localPhys_count (a b : Bool) :
    (Finset.univ.filter (fun S : Finset (Fin 8) => localPhys S a b ∧ S.card = 4)).card =
      if a = true ∧ b = true then 3 else 1 := by
  have hchar : ∀ S : Finset (Fin 8), localPhys S a b ∧ S.card = 4 →
      ((1 : Fin 8) ∈ S ↔ (0 : Fin 8) ∉ S) ∧
      ((3 : Fin 8) ∈ S ↔ (2 : Fin 8) ∉ S) ∧
      ((5 : Fin 8) ∈ S ↔ (4 : Fin 8) ∉ S) ∧
      ((7 : Fin 8) ∈ S ↔ (6 : Fin 8) ∉ S) := by
    intro S ⟨⟨⟨h01, h23, h45, h67, _, _, _⟩, _, _⟩, hcard⟩
    have c01 := pair_card_ge_one S h01
    have c23 := pair_card_ge_one S h23
    have c45 := pair_card_ge_one S h45
    have c67 := pair_card_ge_one S h67
    have hp := fin8_partition_card S
    exact ⟨pair_card_eq_one_iff S (by decide) h01 (by omega),
      pair_card_eq_one_iff S (by decide) h23 (by omega),
      pair_card_eq_one_iff S (by decide) h45 (by omega),
      pair_card_eq_one_iff S (by decide) h67 (by omega)⟩
  cases a <;> cases b
  · have hset :
        Finset.univ.filter (fun S : Finset (Fin 8) => localPhys S false false ∧ S.card = 4) =
        {({1, 3, 4, 6} : Finset (Fin 8))} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hS
        have ⟨h1, h3, h5, h7⟩ := hchar S hS
        rcases hS with ⟨⟨⟨_, _, _, _, h04, _, h56⟩, ha, hb⟩, _⟩
        have h0 : (0 : Fin 8) ∉ S := by simp [← ha]
        have h2 : (2 : Fin 8) ∉ S := by simp [← hb]
        have h4 : (4 : Fin 8) ∈ S := by rcases h04 with h | h; exact absurd h h0; exact h
        have h5n : (5 : Fin 8) ∉ S := by intro h; exact (h5.mp h) h4
        have h6 : (6 : Fin 8) ∈ S := by rcases h56 with h | h; exact absurd h h5n; exact h
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
      · rintro rfl
        simp [localPhys, edge8]
    rw [hset]
    simp
  · have hset :
        Finset.univ.filter (fun S : Finset (Fin 8) => localPhys S false true ∧ S.card = 4) =
        {({1, 2, 4, 6} : Finset (Fin 8))} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hS
        have ⟨h1, h3, h5, h7⟩ := hchar S hS
        rcases hS with ⟨⟨⟨_, _, _, _, h04, _, h56⟩, ha, hb⟩, _⟩
        have h0 : (0 : Fin 8) ∉ S := by simp [← ha]
        have h2 : (2 : Fin 8) ∈ S := hb.mp rfl
        have h4 : (4 : Fin 8) ∈ S := by rcases h04 with h | h; exact absurd h h0; exact h
        have h5n : (5 : Fin 8) ∉ S := by intro h; exact (h5.mp h) h4
        have h6 : (6 : Fin 8) ∈ S := by rcases h56 with h | h; exact absurd h h5n; exact h
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
      · rintro rfl
        simp [localPhys, edge8]
    rw [hset]
    simp
  · have hset :
        Finset.univ.filter (fun S : Finset (Fin 8) => localPhys S true false ∧ S.card = 4) =
        {({0, 3, 4, 6} : Finset (Fin 8))} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hS
        have ⟨h1, h3, h5, h7⟩ := hchar S hS
        rcases hS with ⟨⟨⟨_, _, _, _, _, h24, h56⟩, ha, hb⟩, _⟩
        have h0 : (0 : Fin 8) ∈ S := ha.mp rfl
        have h2 : (2 : Fin 8) ∉ S := by simp [← hb]
        have h4 : (4 : Fin 8) ∈ S := by rcases h24 with h | h; exact absurd h h2; exact h
        have h5n : (5 : Fin 8) ∉ S := by intro h; exact (h5.mp h) h4
        have h6 : (6 : Fin 8) ∈ S := by rcases h56 with h | h; exact absurd h h5n; exact h
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
      · rintro rfl
        simp [localPhys, edge8]
    rw [hset]
    simp
  · have hset :
        Finset.univ.filter (fun S : Finset (Fin 8) => localPhys S true true ∧ S.card = 4) =
        ({({0, 2, 4, 6} : Finset (Fin 8)), {0, 2, 5, 6}, {0, 2, 5, 7}} : Finset (Finset (Fin 8))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hS
        have ⟨h1, h3, h5, h7⟩ := hchar S hS
        rcases hS with ⟨⟨⟨_, _, _, _, _, _, h56⟩, ha, hb⟩, _⟩
        have h0 : (0 : Fin 8) ∈ S := ha.mp rfl
        have h2 : (2 : Fin 8) ∈ S := hb.mp rfl
        by_cases h4 : (4 : Fin 8) ∈ S
        · have h5n : (5 : Fin 8) ∉ S := by intro h; exact (h5.mp h) h4
          have h6 : (6 : Fin 8) ∈ S := by rcases h56 with h | h; exact absurd h h5n; exact h
          left
          ext x
          fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
        · by_cases h6 : (6 : Fin 8) ∈ S
          · right
            left
            ext x
            fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
          · right
            right
            ext x
            fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
      · rintro (rfl | rfl | rfl) <;> simp [localPhys, edge8]
    rw [hset]
    have h12 : ({0, 2, 4, 6} : Finset (Fin 8)) ≠ {0, 2, 5, 6} := by decide
    have h13 : ({0, 2, 4, 6} : Finset (Fin 8)) ≠ {0, 2, 5, 7} := by decide
    have h23 : ({0, 2, 5, 6} : Finset (Fin 8)) ≠ {0, 2, 5, 7} := by decide
    simp [h12, h13, h23]

private def slice {k : Nat} (C : Finset (Fin k × Fin 8)) (i : Fin k) : Finset (Fin 8) :=
  Finset.univ.filter (fun x : Fin 8 => (i, x) ∈ C)

private lemma mem_slice {k : Nat} (C : Finset (Fin k × Fin 8)) (i : Fin k) (x : Fin 8) :
    x ∈ slice C i ↔ (i, x) ∈ C := by
  simp [slice]

private lemma card_eq_sum_slice {k : Nat} (C : Finset (Fin k × Fin 8)) :
    C.card = ∑ i : Fin k, (slice C i).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := C) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    rw [mem_slice, ← hp.2]
    exact hp.1
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    exact Prod.ext (hp1.2.trans hp2.2.symm) heq
  · intro x hx
    rw [mem_slice] at hx
    exact ⟨(i, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

private lemma part1 (k : Nat) (X Y : Finset (Fin k)) :
    let edge := fun (C : Finset (Fin k × Fin 8)) (i : Fin k) (x y : Fin 8) =>
      (i, x) ∈ C ∨ (i, y) ∈ C
    let physical := fun (C : Finset (Fin k × Fin 8)) (X Y : Finset (Fin k)) =>
      (∀ i, edge C i 0 1 ∧ edge C i 2 3 ∧ edge C i 4 5 ∧ edge C i 6 7 ∧
        edge C i 0 4 ∧ edge C i 2 4 ∧ edge C i 5 6) ∧
      (∀ i, i ∈ X ↔ (i, 0) ∈ C) ∧ (∀ i, i ∈ Y ↔ (i, 2) ∈ C)
    (∀ C, physical C X Y → 4 * k ≤ C.card) ∧
    (Finset.univ.filter (fun C : Finset (Fin k × Fin 8) => physical C X Y ∧ C.card = 4 * k)).card =
      3 ^ (X ∩ Y).card := by
  intro edge physical
  have hphys_iff : ∀ C : Finset (Fin k × Fin 8),
      physical C X Y ↔ ∀ i : Fin k, localPhys (slice C i) (decide (i ∈ X)) (decide (i ∈ Y)) := by
    intro C
    constructor
    · intro ⟨he, hx, hy⟩ i
      have hi := he i
      refine ⟨?_, ?_, ?_⟩
      · simpa [edge, edge8, mem_slice] using hi
      · simpa [mem_slice] using hx i
      · simpa [mem_slice] using hy i
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simpa [edge, edge8, mem_slice] using (h i).1
      · intro i
        simpa [mem_slice] using (h i).2.1
      · intro i
        simpa [mem_slice] using (h i).2.2
  have hge : ∀ C : Finset (Fin k × Fin 8), physical C X Y → 4 * k ≤ C.card := by
    intro C hC
    rw [card_eq_sum_slice C]
    rw [hphys_iff] at hC
    calc 4 * k = ∑ _i : Fin k, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin k, (slice C i).card := Finset.sum_le_sum (fun i _ => localPhys_card_ge _ _ _ (hC i))
  refine ⟨hge, ?_⟩
  let F : Fin k → Finset (Finset (Fin 8)) := fun i =>
    Finset.univ.filter (fun S : Finset (Fin 8) =>
      localPhys S (decide (i ∈ X)) (decide (i ∈ Y)) ∧ S.card = 4)
  have hcard_bij :
      (Finset.univ.filter (fun C : Finset (Fin k × Fin 8) => physical C X Y ∧ C.card = 4 * k)).card =
      (Fintype.piFinset F).card := by
    refine Finset.card_bij (fun C _ i => slice C i) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rw [Fintype.mem_piFinset]
      have hloc := (hphys_iff C).mp hC.1
      have hsum : ∑ _i : Fin k, 4 = ∑ i : Fin k, (slice C i).card := by
        rw [← card_eq_sum_slice C, hC.2]
        simp [Nat.mul_comm]
      have hall4 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 4 = (slice C i).card :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => localPhys_card_ge _ _ _ (hloc i))).mp hsum
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc i, (hall4 i (Finset.mem_univ i)).symm⟩
    · intro C1 _ C2 _ heq
      ext ⟨i, x⟩
      have hi := congrFun heq i
      rw [← mem_slice C1 i x, ← mem_slice C2 i x, hi]
    · intro g hg
      rw [Fintype.mem_piFinset] at hg
      let C : Finset (Fin k × Fin 8) := Finset.univ.filter (fun p => p.2 ∈ g p.1)
      have hslice : ∀ i, slice C i = g i := by
        intro i
        ext x
        simp [slice, C]
      refine ⟨C, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hloc : ∀ i, localPhys (g i) (decide (i ∈ X)) (decide (i ∈ Y)) ∧ (g i).card = 4 := by
          intro i
          have := hg i
          simpa [F] using this
        refine ⟨(hphys_iff C).mpr (fun i => by rw [hslice i]; exact (hloc i).1), ?_⟩
        rw [card_eq_sum_slice C]
        simp [hslice, fun i => (hloc i).2, Nat.mul_comm]
      · funext i
        exact hslice i
  rw [hcard_bij, Fintype.card_piFinset]
  have hprod : ∏ i : Fin k, (F i).card = ∏ i : Fin k, (if i ∈ X ∩ Y then 3 else 1) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    dsimp [F]
    rw [localPhys_count]
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext i
  simp

private lemma sum_pow_two_powerset {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, 2 ^ S.card = 3 ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hstep : ∑ x ∈ s.powerset, 2 ^ (insert a x).card = 2 * ∑ x ∈ s.powerset, 2 ^ x.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            rw [Finset.card_insert_of_notMem hax, pow_succ']
          rw [hstep, ih, Finset.card_insert_of_notMem ha, pow_succ']
          omega
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          have := congrArg (fun t => t.erase a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨x, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

private lemma sum_neg_one_pow_powerset {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : Int) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hstep : ∑ x ∈ s.powerset, (-1 : Int) ^ (insert a x).card =
              -(∑ x ∈ s.powerset, (-1 : Int) ^ x.card) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            rw [Finset.card_insert_of_notMem hax, pow_succ']
            ring
          rw [hstep, add_neg_cancel]
          simp [Finset.insert_ne_empty]
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          have := congrArg (fun t => t.erase a) hxy
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨x, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

private def mob {k : Nat} (S X : Finset (Fin k)) : Int :=
  if X ⊆ S then (-1 : Int) ^ (S \ X).card else 0

private def zeta {k : Nat} (X W : Finset (Fin k)) : Int :=
  if W ⊆ X then 1 else 0

private lemma mob_zeta {k : Nat} (S W : Finset (Fin k)) :
    ∑ X : Finset (Fin k), mob S X * zeta X W = if S = W then 1 else 0 := by
  by_cases hWS : W ⊆ S
  · have hfilt :
        ∑ X : Finset (Fin k), mob S X * zeta X W =
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin k) => W ⊆ X ∧ X ⊆ S),
          (-1 : Int) ^ (S \ X).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun X : Finset (Fin k) => W ⊆ X ∧ X ⊆ S)]
      have hzero :
          ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin k) => ¬(W ⊆ X ∧ X ⊆ S)),
            mob S X * zeta X W = 0 := by
        refine Finset.sum_eq_zero ?_
        intro X hX
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        dsimp [mob, zeta]
        by_cases h1 : X ⊆ S <;> by_cases h2 : W ⊆ X <;> simp_all
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl ?_
      intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      simp [mob, zeta, hX.1, hX.2]
    rw [hfilt]
    have hbij :
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin k) => W ⊆ X ∧ X ⊆ S),
          (-1 : Int) ^ (S \ X).card =
        ∑ U ∈ (S \ W).powerset, (-1 : Int) ^ U.card := by
      refine Finset.sum_bij (fun X _ => S \ X) ?_ ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        rw [Finset.mem_powerset]
        intro a ha
        rw [Finset.mem_sdiff] at ha ⊢
        exact ⟨ha.1, fun hw => ha.2 (hX.1 hw)⟩
      · intro X1 hX1 X2 hX2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX1 hX2
        have h1 := Finset.sdiff_sdiff_eq_self hX1.2
        have h2 := Finset.sdiff_sdiff_eq_self hX2.2
        rw [← h1, ← h2, heq]
      · intro U hU
        rw [Finset.mem_powerset] at hU
        refine ⟨S \ U, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Finset.sdiff_subset⟩
          intro a ha
          rw [Finset.mem_sdiff]
          exact ⟨hWS ha, fun hu => (Finset.mem_sdiff.mp (hU hu)).2 ha⟩
        · exact Finset.sdiff_sdiff_eq_self (hU.trans Finset.sdiff_subset)
      · intro X _
        rfl
    rw [hbij, sum_neg_one_pow_powerset]
    have hiff : S \ W = ∅ ↔ S = W := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm h hWS, fun h => h ▸ Finset.Subset.refl _⟩
    by_cases heq : S = W <;> simp [hiff, heq]
  · have hne : S ≠ W := fun h => hWS (h ▸ Finset.Subset.refl _)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro X _
    dsimp [mob, zeta]
    by_cases h1 : X ⊆ S
    · by_cases h2 : W ⊆ X
      · exact absurd (h2.trans h1) hWS
      · simp [h1, h2]
    · simp [h1]

private lemma three_pow_inter_eq_sum {k : Nat} (X Y : Finset (Fin k)) :
    (3 ^ (X ∩ Y).card : Int) =
      ∑ W : Finset (Fin k), zeta X W * zeta Y W * (2 : Int) ^ W.card := by
  have h1 : (3 ^ (X ∩ Y).card : Int) = ∑ W ∈ (X ∩ Y).powerset, (2 : Int) ^ W.card := by
    have hnat := sum_pow_two_powerset (X ∩ Y)
    have hint := congrArg (Nat.cast (R := Int)) hnat
    simpa using hint.symm
  rw [h1]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun W : Finset (Fin k) => W ⊆ X ∩ Y)]
  have hzero :
      ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin k) => ¬ W ⊆ X ∩ Y),
        zeta X W * zeta Y W * (2 : Int) ^ W.card = 0 := by
    refine Finset.sum_eq_zero ?_
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_inter_iff] at hW
    dsimp [zeta]
    by_cases h1 : W ⊆ X <;> by_cases h2 : W ⊆ Y <;> simp_all
  rw [hzero, add_zero]
  have hfilt : Finset.univ.filter (fun W : Finset (Fin k) => W ⊆ X ∩ Y) = (X ∩ Y).powerset := by
    ext W
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl ?_
  intro W hW
  rw [Finset.mem_powerset, Finset.subset_inter_iff] at hW
  simp [zeta, hW.1, hW.2]

private lemma diag_mobius {k : Nat} {R : Type*} [CommRing R] (S T : Finset (Fin k)) :
    ∑ X : Finset (Fin k), ∑ Y : Finset (Fin k),
      (mob S X : R) * ((3 ^ (X ∩ Y).card : Nat) : R) * (mob T Y : R) =
    if S = T then (2 : R) ^ S.card else 0 := by
  have hval : ∀ X Y : Finset (Fin k),
      ((3 ^ (X ∩ Y).card : Nat) : R) =
      ∑ W : Finset (Fin k), (zeta X W : R) * (zeta Y W : R) * (2 : R) ^ W.card := by
    intro X Y
    have hz := congrArg (Int.cast (R := R)) (three_pow_inter_eq_sum X Y)
    simpa using hz
  have hstep1 :
      ∑ X : Finset (Fin k), ∑ Y : Finset (Fin k),
        (mob S X : R) * ((3 ^ (X ∩ Y).card : Nat) : R) * (mob T Y : R) =
      ∑ W : Finset (Fin k),
        (∑ X : Finset (Fin k), (mob S X : R) * (zeta X W : R)) *
        (∑ Y : Finset (Fin k), (mob T Y : R) * (zeta Y W : R)) * (2 : R) ^ W.card := by
    simp_rw [hval, Finset.mul_sum, Finset.sum_mul]
    trans (∑ X : Finset (Fin k), ∑ W : Finset (Fin k), ∑ Y : Finset (Fin k),
        (mob S X : R) * (zeta X W : R) * ((mob T Y : R) * (zeta Y W : R)) * (2 : R) ^ W.card)
    · refine Finset.sum_congr rfl ?_
      intro X _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro W _
      refine Finset.sum_congr rfl ?_
      intro Y _
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro W _
      rw [Finset.sum_comm]
  rw [hstep1]
  have hmz : ∀ A W : Finset (Fin k),
      ∑ X : Finset (Fin k), (mob A X : R) * (zeta X W : R) = if A = W then (1 : R) else 0 := by
    intro A W
    have hz := congrArg (Int.cast (R := R)) (mob_zeta A W)
    by_cases h : A = W <;> simpa [h] using hz
  simp_rw [hmz]
  rw [Finset.sum_eq_single S]
  · by_cases hST : S = T
    · subst hST
      simp
    · simp only [hST, Ne.symm hST, ↓reduceIte, mul_zero, zero_mul]
  · intro W _ hWS
    have hSW : S ≠ W := Ne.symm hWS
    simp [hSW]
  · intro h
    exact absurd (Finset.mem_univ S) h

private lemma log2_ge_one {M : Nat} (hM : 2 ≤ M) : 1 ≤ Nat.log2 M := by
  have hne : M ≠ 0 := by omega
  rw [Nat.le_log2 hne]
  omega

private lemma log2_two_pow_eq (a : Nat) : Nat.log2 (2 ^ a) = a := by
  have hne : 2 ^ a ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos a)
  have hle : a ≤ Nat.log2 (2 ^ a) := (Nat.le_log2 hne).mpr (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ a) < a + 1 := (Nat.log2_lt hne).mpr (by rw [pow_succ]; omega)
  omega

private lemma exists_odd_prime_or_two_pow :
    ∀ M : Nat, 1 ≤ M → (∃ p : Nat, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ M) ∨ ∃ a : Nat, M = 2 ^ a := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
      intro hM1
      by_cases h1 : M = 1
      · right
        exact ⟨0, by simp [h1]⟩
      · by_cases h2 : 2 ∣ M
        · rcases h2 with ⟨m, rfl⟩
          have hm1 : 1 ≤ m := by omega
          have hmlt : m < 2 * m := by omega
          rcases ih m hmlt hm1 with ⟨p, hp, hp2, hpm⟩ | ⟨a, rfl⟩
          · left
            exact ⟨p, hp, hp2, dvd_mul_of_dvd_right hpm 2⟩
          · right
            exact ⟨a + 1, by rw [pow_succ']⟩
        · left
          refine ⟨M.minFac, Nat.minFac_prime h1, ?_, Nat.minFac_dvd M⟩
          intro hEq
          exact h2 (hEq ▸ Nat.minFac_dvd M)

private lemma exists_odd_prime_of_ne_two_pow {M : Nat} (hM : 2 ≤ M) (hne : M ≠ 2 ^ Nat.log2 M) :
    ∃ p : Nat, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ M := by
  rcases exists_odd_prime_or_two_pow M (by omega) with h | ⟨a, rfl⟩
  · exact h
  · exfalso
    exact hne (by rw [log2_two_pow_eq])

private lemma cut_factorize
    (k n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n)
    (hpA : ∀ i, p i ∈ A ∧ p i ∉ D) (hqA : ∀ i, q i ∉ A ∧ q i ∉ D)
    (hcut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hmin : ∀ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) → K ≤ C.sum w) :
    ∃ f g : Finset (Fin n) → Finset (Fin k) → Nat,
      ∀ X Y : Finset (Fin k),
        (Finset.univ.filter (fun C : Finset (Fin n) =>
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card =
        ∑ U ∈ D.powerset, f U X * g U Y := by
  let L : Finset (Fin n) := A \ D
  let R : Finset (Fin n) := (Finset.univ \ A) \ D
  have hDL : Disjoint D L := Finset.disjoint_sdiff
  have hDR : Disjoint D R := Finset.disjoint_sdiff
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [L, R, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxL hxR
    exact hxR.1 hxL.1
  have hpart : ∀ x : Fin n, x ∈ D ∨ x ∈ L ∨ x ∈ R := by
    intro x
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · by_cases hxA : x ∈ A
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxD⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩, hxD⟩))
  have hnoLR : ∀ e ∈ G, ¬(e.1 ∈ L ∧ e.2 ∈ R) ∧ ¬(e.1 ∈ R ∧ e.2 ∈ L) := by
    intro e he
    constructor
    · rintro ⟨h1, h2⟩
      simp only [L, R, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 ((hcut e he h1.2 h2.2).mp h1.1)
    · rintro ⟨h1, h2⟩
      simp only [L, R, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 ((hcut e he h1.2 h2.2).mpr h2.1)
  let edgesD : Finset (Fin n × Fin n) := G.filter (fun e => e.1 ∈ D ∧ e.2 ∈ D)
  let edgesL : Finset (Fin n × Fin n) := G.filter (fun e => e.1 ∈ L ∨ e.2 ∈ L)
  let edgesR : Finset (Fin n × Fin n) := G.filter (fun e => e.1 ∈ R ∨ e.2 ∈ R)
  let covD : Finset (Fin n) → Prop := fun U => ∀ e ∈ edgesD, e.1 ∈ U ∨ e.2 ∈ U
  let covL : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun U CL => ∀ e ∈ edgesL, e.1 ∈ U ∪ CL ∨ e.2 ∈ U ∪ CL
  let covR : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun U CR => ∀ e ∈ edgesR, e.1 ∈ U ∪ CR ∨ e.2 ∈ U ∪ CR
  have hcov_iff : ∀ U CL CR : Finset (Fin n), U ⊆ D → CL ⊆ L → CR ⊆ R →
      ((∀ e ∈ G, e.1 ∈ U ∪ CL ∪ CR ∨ e.2 ∈ U ∪ CL ∪ CR) ↔
        covD U ∧ covL U CL ∧ covR U CR) := by
    intro U CL CR hUD hCL hCR
    constructor
    · intro hC
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [edgesD, Finset.mem_filter] at he
        rcases hC e he.1 with h1 | h2
        · left
          simp only [Finset.mem_union] at h1
          rcases h1 with (h1 | h1) | h1
          · exact h1
          · exact absurd (hCL h1) (Finset.disjoint_left.mp hDL he.2.1)
          · exact absurd (hCR h1) (Finset.disjoint_left.mp hDR he.2.1)
        · right
          simp only [Finset.mem_union] at h2
          rcases h2 with (h2 | h2) | h2
          · exact h2
          · exact absurd (hCL h2) (Finset.disjoint_left.mp hDL he.2.2)
          · exact absurd (hCR h2) (Finset.disjoint_left.mp hDR he.2.2)
      · intro e he
        simp only [edgesL, Finset.mem_filter] at he
        have hnotR1 : e.1 ∉ R := by
          intro hR1
          rcases he.2 with hL1 | hL2
          · exact Finset.disjoint_left.mp hLR hL1 hR1
          · exact (hnoLR e he.1).2 ⟨hR1, hL2⟩
        have hnotR2 : e.2 ∉ R := by
          intro hR2
          rcases he.2 with hL1 | hL2
          · exact (hnoLR e he.1).1 ⟨hL1, hR2⟩
          · exact Finset.disjoint_left.mp hLR hL2 hR2
        rcases hC e he.1 with h1 | h2
        · left
          simp only [Finset.mem_union] at h1 ⊢
          rcases h1 with (h1 | h1) | h1
          · exact Or.inl h1
          · exact Or.inr h1
          · exact absurd (hCR h1) hnotR1
        · right
          simp only [Finset.mem_union] at h2 ⊢
          rcases h2 with (h2 | h2) | h2
          · exact Or.inl h2
          · exact Or.inr h2
          · exact absurd (hCR h2) hnotR2
      · intro e he
        simp only [edgesR, Finset.mem_filter] at he
        have hnotL1 : e.1 ∉ L := by
          intro hL1
          rcases he.2 with hR1 | hR2
          · exact Finset.disjoint_left.mp hLR hL1 hR1
          · exact (hnoLR e he.1).1 ⟨hL1, hR2⟩
        have hnotL2 : e.2 ∉ L := by
          intro hL2
          rcases he.2 with hR1 | hR2
          · exact (hnoLR e he.1).2 ⟨hR1, hL2⟩
          · exact Finset.disjoint_left.mp hLR hL2 hR2
        rcases hC e he.1 with h1 | h2
        · left
          simp only [Finset.mem_union] at h1 ⊢
          rcases h1 with (h1 | h1) | h1
          · exact Or.inl h1
          · exact absurd (hCL h1) hnotL1
          · exact Or.inr h1
        · right
          simp only [Finset.mem_union] at h2 ⊢
          rcases h2 with (h2 | h2) | h2
          · exact Or.inl h2
          · exact absurd (hCL h2) hnotL2
          · exact Or.inr h2
    · intro ⟨hD, hL, hR⟩ e he
      rcases hpart e.1 with h1D | h1L | h1R
      · rcases hpart e.2 with h2D | h2L | h2R
        · have heD : e ∈ edgesD := Finset.mem_filter.mpr ⟨he, h1D, h2D⟩
          rcases hD e heD with h | h <;> simp [h]
        · have heL : e ∈ edgesL := Finset.mem_filter.mpr ⟨he, Or.inr h2L⟩
          rcases hL e heL with h | h <;> rcases Finset.mem_union.mp h with h | h <;> simp [h]
        · have heR : e ∈ edgesR := Finset.mem_filter.mpr ⟨he, Or.inr h2R⟩
          rcases hR e heR with h | h
          · left
            simp only [Finset.mem_union] at h ⊢
            rcases h with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
          · right
            simp only [Finset.mem_union] at h ⊢
            rcases h with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
      · have heL : e ∈ edgesL := Finset.mem_filter.mpr ⟨he, Or.inl h1L⟩
        rcases hL e heL with h | h <;> rcases Finset.mem_union.mp h with h | h <;> simp [h]
      · have heR : e ∈ edgesR := Finset.mem_filter.mpr ⟨he, Or.inl h1R⟩
        rcases hR e heR with h | h
        · left
          simp only [Finset.mem_union] at h ⊢
          rcases h with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · right
          simp only [Finset.mem_union] at h ⊢
          rcases h with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
  have hsum_union : ∀ U CL CR : Finset (Fin n), U ⊆ D → CL ⊆ L → CR ⊆ R →
      (U ∪ CL ∪ CR).sum w = U.sum w + CL.sum w + CR.sum w := by
    intro U CL CR hUD hCL hCR
    have hd1 : Disjoint U CL := hDL.mono hUD hCL
    have hd2 : Disjoint (U ∪ CL) CR := by
      rw [Finset.disjoint_union_left]
      exact ⟨hDR.mono hUD hCR, hLR.mono hCL hCR⟩
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  let good : Finset (Fin n) → Prop := fun U =>
    U ⊆ D ∧ covD U ∧ I ∩ D ⊆ U ∧ Disjoint U (O ∩ D) ∧
    ∃ CL CR : Finset (Fin n), CL ⊆ L ∧ CR ⊆ R ∧ covL U CL ∧ covR U CR ∧
      U.sum w + CL.sum w + CR.sum w = K
  let f : Finset (Fin n) → Finset (Fin k) → Nat := fun U X =>
    if hU : good U then
      let wL := (Classical.choose hU.2.2.2.2).sum w
      (L.powerset.filter (fun CL =>
        covL U CL ∧ CL.sum w = wL ∧ I ∩ L ⊆ CL ∧ Disjoint CL (O ∩ L) ∧
        ∀ i, i ∈ X ↔ p i ∈ CL)).card
    else 0
  let g : Finset (Fin n) → Finset (Fin k) → Nat := fun U Y =>
    if hU : good U then
      let wR := (Classical.choose (Classical.choose_spec hU.2.2.2.2)).sum w
      (R.powerset.filter (fun CR =>
        covR U CR ∧ CR.sum w = wR ∧ I ∩ R ⊆ CR ∧ Disjoint CR (O ∩ R) ∧
        ∀ i, i ∈ Y ↔ q i ∈ CR)).card
    else 0
  refine ⟨f, g, ?_⟩
  intro X Y
  let S_all : Finset (Finset (Fin n)) := Finset.univ.filter (fun C : Finset (Fin n) =>
    (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
    (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))
  have hfib : S_all.card = ∑ U ∈ D.powerset, (S_all.filter (fun C => C ∩ D = U)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro C _
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro U hUD_mem
  have hUD : U ⊆ D := Finset.mem_powerset.mp hUD_mem
  by_cases hU : good U
  · let CL0 := Classical.choose hU.2.2.2.2
    let CR0 := Classical.choose (Classical.choose_spec hU.2.2.2.2)
    have h0 : CL0 ⊆ L ∧ CR0 ⊆ R ∧ covL U CL0 ∧ covR U CR0 ∧
        U.sum w + CL0.sum w + CR0.sum w = K :=
      Classical.choose_spec (Classical.choose_spec hU.2.2.2.2)
    have hoptL : ∀ CL, CL ⊆ L → covL U CL → CL0.sum w ≤ CL.sum w := by
      intro CL hCL hcovCL
      have hCcov : ∀ e ∈ G, e.1 ∈ U ∪ CL ∪ CR0 ∨ e.2 ∈ U ∪ CL ∪ CR0 :=
        (hcov_iff U CL CR0 hUD hCL h0.2.1).mpr ⟨hU.2.1, hcovCL, h0.2.2.2.1⟩
      have hK := hmin (U ∪ CL ∪ CR0) hCcov
      rw [hsum_union U CL CR0 hUD hCL h0.2.1] at hK
      omega
    have hoptR : ∀ CR, CR ⊆ R → covR U CR → CR0.sum w ≤ CR.sum w := by
      intro CR hCR hcovCR
      have hCcov : ∀ e ∈ G, e.1 ∈ U ∪ CL0 ∪ CR ∨ e.2 ∈ U ∪ CL0 ∪ CR :=
        (hcov_iff U CL0 CR hUD h0.1 hCR).mpr ⟨hU.2.1, h0.2.2.1, hcovCR⟩
      have hK := hmin (U ∪ CL0 ∪ CR) hCcov
      rw [hsum_union U CL0 CR hUD h0.1 hCR] at hK
      omega
    let SL := L.powerset.filter (fun CL =>
      covL U CL ∧ CL.sum w = CL0.sum w ∧ I ∩ L ⊆ CL ∧ Disjoint CL (O ∩ L) ∧
      ∀ i, i ∈ X ↔ p i ∈ CL)
    let SR := R.powerset.filter (fun CR =>
      covR U CR ∧ CR.sum w = CR0.sum w ∧ I ∩ R ⊆ CR ∧ Disjoint CR (O ∩ R) ∧
      ∀ i, i ∈ Y ↔ q i ∈ CR)
    have hfg : f U X * g U Y = (SL ×ˢ SR).card := by
      rw [Finset.card_product]
      simp [f, g, hU, SL, SR, CL0, CR0]
    rw [hfg]
    refine Finset.card_bij (fun C _ => (C ∩ L, C ∩ R)) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, S_all, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨⟨hCcov, hCw, hIC, hCO, hCX, hCY⟩, hCD⟩
      have hCeq : C = U ∪ (C ∩ L) ∪ (C ∩ R) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases hpart x with hxD | hxL | hxR
          · left; left; rw [← hCD]; exact Finset.mem_inter.mpr ⟨hx, hxD⟩
          · left; right; exact ⟨hx, hxL⟩
          · right; exact ⟨hx, hxR⟩
        · rintro ((hx | ⟨hx, _⟩) | ⟨hx, _⟩)
          · rw [← hCD] at hx; exact (Finset.mem_inter.mp hx).1
          · exact hx
          · exact hx
      have hCL_sub : C ∩ L ⊆ L := Finset.inter_subset_right
      have hCR_sub : C ∩ R ⊆ R := Finset.inter_subset_right
      rw [hCeq] at hCcov hCw
      have hcovs := (hcov_iff U (C ∩ L) (C ∩ R) hUD hCL_sub hCR_sub).mp hCcov
      rw [hsum_union U (C ∩ L) (C ∩ R) hUD hCL_sub hCR_sub] at hCw
      have hleL := hoptL (C ∩ L) hCL_sub hcovs.2.1
      have hleR := hoptR (C ∩ R) hCR_sub hcovs.2.2
      have heqL : (C ∩ L).sum w = CL0.sum w := by omega
      have heqR : (C ∩ R).sum w = CR0.sum w := by omega
      rw [Finset.mem_product]
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCL_sub, hcovs.2.1, heqL, ?_, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_inter.mpr ⟨hIC (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
        · exact hCO.mono Finset.inter_subset_left Finset.inter_subset_left
        · intro i
          have hpiL : p i ∈ L := Finset.mem_sdiff.mpr (hpA i)
          simp [hCX i, hpiL]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCR_sub, hcovs.2.2, heqR, ?_, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_inter.mpr ⟨hIC (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
        · exact hCO.mono Finset.inter_subset_left Finset.inter_subset_left
        · intro i
          have hqiR : q i ∈ R :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hqA i).1⟩, (hqA i).2⟩
          simp [hCY i, hqiR]
    · intro C1 hC1 C2 hC2 heq
      simp only [Finset.mem_filter] at hC1 hC2
      have h1 : C1 ∩ L = C2 ∩ L := congrArg Prod.fst heq
      have h2 : C1 ∩ R = C2 ∩ R := congrArg Prod.snd heq
      have h3 : C1 ∩ D = C2 ∩ D := hC1.2.trans hC2.2.symm
      ext x
      rcases hpart x with hxD | hxL | hxR
      · have := congrArg (fun t => x ∈ t) h3; simpa [hxD] using this
      · have := congrArg (fun t => x ∈ t) h1; simpa [hxL] using this
      · have := congrArg (fun t => x ∈ t) h2; simpa [hxR] using this
    · intro pair hpair
      rw [Finset.mem_product] at hpair
      rcases pair with ⟨CL, CR⟩
      simp only [SL, SR, Finset.mem_filter, Finset.mem_powerset] at hpair
      rcases hpair with ⟨⟨hCL, hcovL, hwL, hIL, hOL, hXL⟩, ⟨hCR, hcovR, hwR, hIR, hOR, hYR⟩⟩
      let C := U ∪ CL ∪ CR
      have hCD : C ∩ D = U := by
        ext x
        simp only [C, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxU | hxCL) | hxCR, hxD⟩
          · exact hxU
          · exact absurd (hCL hxCL) (Finset.disjoint_left.mp hDL hxD)
          · exact absurd (hCR hxCR) (Finset.disjoint_left.mp hDR hxD)
        · intro hxU
          exact ⟨Or.inl (Or.inl hxU), hUD hxU⟩
      have hCL_eq : C ∩ L = CL := by
        ext x
        simp only [C, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxU | hxCL) | hxCR, hxL⟩
          · exact absurd hxL (Finset.disjoint_left.mp hDL (hUD hxU))
          · exact hxCL
          · exact absurd (hCR hxCR) (Finset.disjoint_left.mp hLR hxL)
        · intro hxCL
          exact ⟨Or.inl (Or.inr hxCL), hCL hxCL⟩
      have hCR_eq : C ∩ R = CR := by
        ext x
        simp only [C, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hxU | hxCL) | hxCR, hxR⟩
          · exact absurd hxR (Finset.disjoint_left.mp hDR (hUD hxU))
          · exact absurd hxR (Finset.disjoint_left.mp hLR (hCL hxCL))
          · exact hxCR
        · intro hxCR
          exact ⟨Or.inr hxCR, hCR hxCR⟩
      refine ⟨C, ?_, Prod.ext hCL_eq hCR_eq⟩
      refine Finset.mem_filter.mpr ⟨?_, hCD⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hcov_iff U CL CR hUD hCL hCR).mpr ⟨hU.2.1, hcovL, hcovR⟩
      · rw [hsum_union U CL CR hUD hCL hCR, hwL, hwR, h0.2.2.2.2]
      · intro x hxI
        rcases hpart x with hxD | hxL | hxR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hU.2.2.1 (Finset.mem_inter.mpr ⟨hxI, hxD⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hIL (Finset.mem_inter.mpr ⟨hxI, hxL⟩)))
        · exact Finset.mem_union_right _ (hIR (Finset.mem_inter.mpr ⟨hxI, hxR⟩))
      · rw [Finset.disjoint_left]
        intro x hxC hxO
        simp only [C, Finset.mem_union] at hxC
        rcases hxC with (hxU | hxCL) | hxCR
        · exact Finset.disjoint_left.mp hU.2.2.2.1 hxU (Finset.mem_inter.mpr ⟨hxO, hUD hxU⟩)
        · exact Finset.disjoint_left.mp hOL hxCL (Finset.mem_inter.mpr ⟨hxO, hCL hxCL⟩)
        · exact Finset.disjoint_left.mp hOR hxCR (Finset.mem_inter.mpr ⟨hxO, hCR hxCR⟩)
      · intro i
        have hpiL : p i ∈ L := Finset.mem_sdiff.mpr (hpA i)
        have hpi_iff : p i ∈ C ↔ p i ∈ CL := by
          rw [← hCL_eq]
          simp [hpiL]
        rw [hpi_iff, hXL i]
      · intro i
        have hqiR : q i ∈ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hqA i).1⟩, (hqA i).2⟩
        have hqi_iff : q i ∈ C ↔ q i ∈ CR := by
          rw [← hCR_eq]
          simp [hqiR]
        rw [hqi_iff, hYR i]
  · simp only [f, g, hU, ↓reduceDIte, mul_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC hCD
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨hCcov, hCw, hIC, hCO, _, _⟩
    have hCeq : C = U ∪ (C ∩ L) ∪ (C ∩ R) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases hpart x with hxD | hxL | hxR
        · left; left; rw [← hCD]; exact Finset.mem_inter.mpr ⟨hx, hxD⟩
        · left; right; exact ⟨hx, hxL⟩
        · right; exact ⟨hx, hxR⟩
      · rintro ((hx | ⟨hx, _⟩) | ⟨hx, _⟩)
        · rw [← hCD] at hx; exact (Finset.mem_inter.mp hx).1
        · exact hx
        · exact hx
    rw [hCeq] at hCcov hCw
    have hcovs := (hcov_iff U (C ∩ L) (C ∩ R) hUD Finset.inter_subset_right Finset.inter_subset_right).mp hCcov
    rw [hsum_union U (C ∩ L) (C ∩ R) hUD Finset.inter_subset_right Finset.inter_subset_right] at hCw
    apply hU
    refine ⟨hUD, hcovs.1, ?_, ?_, C ∩ L, C ∩ R, Finset.inter_subset_right,
      Finset.inter_subset_right, hcovs.2.1, hcovs.2.2, hCw⟩
    · intro x hx
      rw [← hCD]
      exact Finset.mem_inter.mpr ⟨hIC (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    · rw [← hCD]
      exact hCO.mono Finset.inter_subset_left Finset.inter_subset_left

private lemma lower_bound_odd_prime
    {k M t p : Nat} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpM : p ∣ M)
    {Idx : Type*} [Fintype Idx] (hIdx : Fintype.card Idx = t)
    (Amat : Finset (Fin k) → Idx → ZMod M) (Bmat : Idx → Finset (Fin k) → ZMod M)
    (hAB : ∀ S T : Finset (Fin k),
      ∑ U : Idx, Amat S U * Bmat U T = if S = T then (2 : ZMod M) ^ S.card else 0) :
    2 ^ k ≤ t := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ZMod M →+* ZMod p := ZMod.castHom hpM (ZMod p)
  let Abar : Finset (Fin k) → Idx → ZMod p := fun S U => φ (Amat S U)
  let Bbar : Idx → Finset (Fin k) → ZMod p := fun U T => φ (Bmat U T)
  have hbar : ∀ S T : Finset (Fin k),
      ∑ U : Idx, Abar S U * Bbar U T = if S = T then (2 : ZMod p) ^ S.card else 0 := by
    intro S T
    have h := congrArg φ (hAB S T)
    have hφ2 : φ 2 = 2 := map_ofNat φ 2
    by_cases hST : S = T <;> simpa [Abar, Bbar, hST, map_sum, map_mul, map_pow, hφ2] using h
  let Φ : (Finset (Fin k) → ZMod p) → (Idx → ZMod p) := fun v U => ∑ T, Bbar U T * v T
  let Ψ : (Idx → ZMod p) → (Finset (Fin k) → ZMod p) := fun u S => ∑ U, Abar S U * u U
  have hcomp : ∀ v S, Ψ (Φ v) S = (2 : ZMod p) ^ S.card * v S := by
    intro v S
    dsimp [Ψ, Φ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hre :
        ∑ T : Finset (Fin k), ∑ U : Idx, Abar S U * (Bbar U T * v T) =
        ∑ T : Finset (Fin k), (∑ U : Idx, Abar S U * Bbar U T) * v T := by
      refine Finset.sum_congr rfl ?_
      intro T _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro U _
      ring
    rw [hre]
    simp_rw [hbar]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      simp [Ne.symm hTS]
    · intro h
      exact absurd (Finset.mem_univ S) h
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hinj : Function.Injective Φ := by
    intro v1 v2 heq
    funext S
    have h1 := congrFun (congrArg Ψ heq) S
    rw [hcomp, hcomp] at h1
    exact mul_left_cancel₀ (pow_ne_zero S.card h2ne) h1
  have hcard := Fintype.card_le_of_injective Φ hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_finset, Fintype.card_fin, hIdx] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

private lemma lower_bound_two_pow
    {k e t : Nat} (he : 1 ≤ e)
    {Idx : Type*} [Fintype Idx] (hIdx : Fintype.card Idx = t)
    (Amat : Finset (Fin k) → Idx → ZMod (2 ^ e)) (Bmat : Idx → Finset (Fin k) → ZMod (2 ^ e))
    (hAB : ∀ S T : Finset (Fin k),
      ∑ U : Idx, Amat S U * Bmat U T = if S = T then (2 : ZMod (2 ^ e)) ^ S.card else 0) :
    (Finset.univ.filter (fun S : Finset (Fin k) => S.card < e)).card ≤ t := by
  let M := 2 ^ e
  have hMpos : 0 < M := Nat.two_pow_pos e
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  let mapA : (Idx → ZMod M) → (Finset (Fin k) → ZMod M) := fun u S => ∑ U : Idx, Amat S U * u U
  have hmapA_zero : mapA 0 = 0 := by
    funext S
    simp [mapA]
  have hmapA_add : ∀ u v, mapA (u + v) = mapA u + mapA v := by
    intro u v
    funext S
    simp [mapA, mul_add, Finset.sum_add_distrib]
  have hmapA_sub : ∀ u v, mapA (u - v) = mapA u - mapA v := by
    intro u v
    funext S
    simp [mapA, mul_sub, Finset.sum_sub_distrib]
  let H : Finset (Finset (Fin k) → ZMod M) := Finset.univ.image mapA
  let H2 : Finset (Finset (Fin k) → ZMod M) := H.filter (fun x => x + x = 0)
  let twoH : Finset (Finset (Fin k) → ZMod M) := H.image (fun x => x + x)
  have hH_add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    exact Finset.mem_image.mpr ⟨u + v, Finset.mem_univ _, hmapA_add u v⟩
  have hH_sub : ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    exact Finset.mem_image.mpr ⟨u - v, Finset.mem_univ _, hmapA_sub u v⟩
  have h0_twoH : (0 : Finset (Fin k) → ZMod M) ∈ twoH := by
    refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hmapA_zero⟩
  have hH_eq : H.card = H2.card * twoH.card := by
    have hfib : H.card = ∑ y ∈ twoH, (H.filter (fun x => x + x = y)).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hfib]
    have hconst : ∀ y ∈ twoH, (H.filter (fun x => x + x = y)).card = H2.card := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x0, hx0H, rfl⟩
      refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine Finset.mem_filter.mpr ⟨hH_sub x hx.1 x0 hx0H, ?_⟩
        funext S
        have hS := congrFun hx.2 S
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hS ⊢
        calc (x S - x0 S) + (x S - x0 S) = (x S + x S) - (x0 S + x0 S) := by ring
          _ = 0 := by rw [hS, sub_self]
      · intro x1 _ x2 _ heq
        exact sub_left_inj.mp heq
      · intro z hz
        simp only [H2, Finset.mem_filter] at hz
        refine ⟨z + x0, Finset.mem_filter.mpr ⟨hH_add z hz.1 x0 hx0H, ?_⟩, add_sub_cancel_right z x0⟩
        funext S
        have hS := congrFun hz.2 S
        simp only [Pi.add_apply, Pi.zero_apply] at hS ⊢
        calc (z S + x0 S) + (z S + x0 S) = (z S + z S) + (x0 S + x0 S) := by ring
          _ = 0 + (x0 S + x0 S) := by rw [hS]
          _ = x0 S + x0 S := zero_add _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hH_le : H.card ≤ 2 ^ t * twoH.card := by
    let cVec : (Idx → Bool) → (Idx → ZMod M) := fun c U => if c U then 1 else 0
    let coset : (Idx → Bool) → Finset (Finset (Fin k) → ZMod M) :=
      fun c => twoH.image (fun z => mapA (cVec c) + z)
    have hsub : H ⊆ Finset.univ.biUnion coset := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨u, _, rfl⟩
      let c : Idx → Bool := fun U => decide ((u U).val % 2 = 1)
      let w : Idx → ZMod M := fun U => (((u U).val / 2 : Nat) : ZMod M)
      have hu_eq : u = cVec c + (w + w) := by
        funext U
        have hdiv : (u U).val = (u U).val % 2 + 2 * ((u U).val / 2) := by omega
        have hcast : ((u U).val : ZMod M) = u U := ZMod.natCast_zmod_val (u U)
        rw [← hcast, hdiv]
        have hmod : (u U).val % 2 = 0 ∨ (u U).val % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · simp [cVec, c, w, h0, two_mul]
        · simp [cVec, c, w, h1, two_mul]
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_univ c, ?_⟩
      refine Finset.mem_image.mpr ⟨mapA w + mapA w, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨mapA w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, rfl⟩
      · rw [← hmapA_add w w, ← hmapA_add (cVec c) (w + w), ← hu_eq]
    calc H.card ≤ (Finset.univ.biUnion coset).card := Finset.card_le_card hsub
      _ ≤ ∑ c : Idx → Bool, (coset c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Idx → Bool, twoH.card := Finset.sum_le_sum (fun c _ => Finset.card_image_le)
      _ = 2 ^ t * twoH.card := by
            simp [hIdx]
  let S0 : Finset (Finset (Fin k)) := Finset.univ.filter (fun S : Finset (Fin k) => S.card < e)
  let emb : Finset (Finset (Fin k)) → (Finset (Fin k) → ZMod M) :=
    fun T S => if S ∈ T then (2 : ZMod M) ^ (e - 1) else 0
  have h2pow_ne : (2 : ZMod M) ^ (e - 1) ≠ 0 := by
    intro h0
    have h0' : ((2 ^ (e - 1) : Nat) : ZMod M) = 0 := by simpa using h0
    have hdiv : M ∣ 2 ^ (e - 1) := (ZMod.natCast_eq_zero_iff (2 ^ (e - 1)) M).mp h0'
    have hle : M ≤ 2 ^ (e - 1) := Nat.le_of_dvd (Nat.two_pow_pos _) hdiv
    have hlt : 2 ^ (e - 1) < M := by
      dsimp [M]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have h2pow_double : (2 : ZMod M) ^ (e - 1) + (2 : ZMod M) ^ (e - 1) = 0 := by
    have hnat : 2 ^ (e - 1) + 2 ^ (e - 1) = M := by
      dsimp [M]
      have heq : e = (e - 1) + 1 := by omega
      conv_rhs => rw [heq, pow_succ]
      omega
    have hcast : ((2 ^ (e - 1) + 2 ^ (e - 1) : Nat) : ZMod M) = 0 := by
      rw [hnat]
      exact ZMod.natCast_self M
    simpa using hcast
  have hemb_mem : ∀ T ∈ S0.powerset, emb T ∈ H2 := by
    intro T hT
    have hTS0 : T ⊆ S0 := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · let uT : Idx → ZMod M := fun U =>
        ∑ S' ∈ T, Bmat U S' * (2 : ZMod M) ^ (e - 1 - S'.card)
      refine Finset.mem_image.mpr ⟨uT, Finset.mem_univ _, ?_⟩
      funext S
      dsimp [mapA, uT]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hre :
          ∑ S' ∈ T, ∑ U : Idx, Amat S U * (Bmat U S' * (2 : ZMod M) ^ (e - 1 - S'.card)) =
          ∑ S' ∈ T, (∑ U : Idx, Amat S U * Bmat U S') * (2 : ZMod M) ^ (e - 1 - S'.card) := by
        refine Finset.sum_congr rfl ?_
        intro S' _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro U _
        ring
      rw [hre]
      simp_rw [hAB]
      by_cases hST : S ∈ T
      · rw [Finset.sum_eq_single S]
        · have hSlt : S.card < e := (Finset.mem_filter.mp (hTS0 hST)).2
          have hexp : S.card + (e - 1 - S.card) = e - 1 := by omega
          simp only [↓reduceIte, emb, hST]
          rw [← pow_add, hexp]
        · intro S' _ hne
          simp [Ne.symm hne]
        · intro h
          exact absurd hST h
      · simp only [emb, hST, ↓reduceIte]
        refine Finset.sum_eq_zero ?_
        intro S' hS'
        have hne : S ≠ S' := fun h => hST (h ▸ hS')
        simp [hne]
    · funext S
      simp only [Pi.add_apply, Pi.zero_apply, emb]
      by_cases hST : S ∈ T
      · simp [hST, h2pow_double]
      · simp [hST]
  have hemb_inj : Set.InjOn emb (S0.powerset : Set (Finset (Finset (Fin k)))) := by
    intro T1 _ T2 _ heq
    ext S
    have hS := congrFun heq S
    dsimp [emb] at hS
    by_cases h1 : S ∈ T1 <;> by_cases h2 : S ∈ T2
    · simp [h1, h2]
    · exfalso; simp [h1, h2] at hS; exact h2pow_ne hS
    · exfalso; simp [h1, h2] at hS; exact h2pow_ne hS.symm
    · simp [h1, h2]
  have hH2_ge : 2 ^ S0.card ≤ H2.card := by
    calc 2 ^ S0.card = S0.powerset.card := (Finset.card_powerset S0).symm
      _ = (S0.powerset.image emb).card := (Finset.card_image_of_injOn hemb_inj).symm
      _ ≤ H2.card := Finset.card_le_card (Finset.image_subset_iff.mpr hemb_mem)
  have htwoH_pos : 0 < twoH.card := Finset.card_pos.mpr ⟨0, h0_twoH⟩
  have hH2_le : H2.card ≤ 2 ^ t := by
    have hmul : H2.card * twoH.card ≤ 2 ^ t * twoH.card := by
      rw [← hH_eq]
      exact hH_le
    exact Nat.le_of_mul_le_mul_right hmul htwoH_pos
  have hpow : 2 ^ S0.card ≤ 2 ^ t := le_trans hH2_ge hH2_le
  exact (Nat.pow_le_pow_iff_right (by omega)).mp hpow

private lemma lower_bound (k h M : Nat) (hM : 2 ≤ M)
    (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n)
    (hD : D.card ≤ h)
    (hpA : ∀ i, p i ∈ A ∧ p i ∉ D) (hqA : ∀ i, q i ∉ A ∧ q i ∉ D)
    (hcut : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A))
    (hmin : ∀ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) → K ≤ C.sum w)
    (hcnt : ∀ X Y : Finset (Fin k),
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card % M =
      3 ^ (X ∩ Y).card % M) :
    (if M = 2 ^ Nat.log2 M then
      (Finset.univ.filter (fun S : Finset (Fin k) => S.card < Nat.log2 M)).card
    else 2 ^ k) ≤ 2 ^ h := by
  rcases cut_factorize k n K G w D A I O p q hpA hqA hcut hmin with ⟨f, g, hfg⟩
  let Idx := { U // U ∈ D.powerset }
  have hIdx : Fintype.card Idx = 2 ^ D.card :=
    (Fintype.card_coe D.powerset).trans (Finset.card_powerset D)
  have hval_zmod : ∀ X Y : Finset (Fin k),
      ((3 ^ (X ∩ Y).card : Nat) : ZMod M) =
      ∑ U : Idx, ((f U.1 X : Nat) : ZMod M) * ((g U.1 Y : Nat) : ZMod M) := by
    intro X Y
    have hmod : (∑ U ∈ D.powerset, f U X * g U Y) % M = 3 ^ (X ∩ Y).card % M := by
      rw [← hfg X Y]
      exact hcnt X Y
    have hz : ((∑ U ∈ D.powerset, f U X * g U Y : Nat) : ZMod M) =
        ((3 ^ (X ∩ Y).card : Nat) : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff' _ _ M).mpr hmod
    rw [← hz]
    simp only [Nat.cast_sum, Nat.cast_mul]
    rw [← Finset.sum_attach D.powerset]
    rfl
  let Amat : Finset (Fin k) → Idx → ZMod M :=
    fun S U => ∑ X : Finset (Fin k), (mob S X : ZMod M) * ((f U.1 X : Nat) : ZMod M)
  let Bmat : Idx → Finset (Fin k) → ZMod M :=
    fun U T => ∑ Y : Finset (Fin k), ((g U.1 Y : Nat) : ZMod M) * (mob T Y : ZMod M)
  have hAB : ∀ S T : Finset (Fin k),
      ∑ U : Idx, Amat S U * Bmat U T = if S = T then (2 : ZMod M) ^ S.card else 0 := by
    intro S T
    have hlhs :
        ∑ U : Idx, Amat S U * Bmat U T =
        ∑ X : Finset (Fin k), ∑ Y : Finset (Fin k),
          (mob S X : ZMod M) *
          (∑ U : Idx, ((f U.1 X : Nat) : ZMod M) * ((g U.1 Y : Nat) : ZMod M)) *
          (mob T Y : ZMod M) := by
      dsimp [Amat, Bmat]
      trans (∑ U : Idx, ∑ X : Finset (Fin k), ∑ Y : Finset (Fin k),
          (mob S X : ZMod M) * (((f U.1 X : Nat) : ZMod M) * ((g U.1 Y : Nat) : ZMod M)) *
          (mob T Y : ZMod M))
      · refine Finset.sum_congr rfl ?_
        intro U _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro X _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro Y _
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro X _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro Y _
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [hlhs]
    simp_rw [← hval_zmod]
    exact diag_mobius S T
  have hDpow : 2 ^ D.card ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hD
  split_ifs with hpow2
  · have he1 : 1 ≤ Nat.log2 M := log2_ge_one hM
    revert Amat Bmat hAB hval_zmod hcnt hM
    generalize Nat.log2 M = e at hpow2 he1 ⊢
    subst hpow2
    intro hM hcnt hval_zmod Amat Bmat hAB
    exact le_trans (lower_bound_two_pow he1 hIdx Amat Bmat hAB) hDpow
  · rcases exists_odd_prime_of_ne_two_pow hM hpow2 with ⟨p, hp, hp2, hpM⟩
    exact le_trans (lower_bound_odd_prime hp hp2 hpM hIdx Amat Bmat hAB) hDpow

private inductive Vert (k h r : Nat) : Type
  | cut : Fin h → Vert k h r
  | cutL : Fin h → Vert k h r
  | cutR : Fin h → Vert k h r
  | selL : Fin r → Vert k h r
  | selR : Fin r → Vert k h r
  | portL : Fin k → Vert k h r
  | portR : Fin k → Vert k h r
  | freeL : Fin k → Vert k h r
  deriving DecidableEq

private def vertEquivSum (k h r : Nat) :
    Vert k h r ≃
      (((((((Fin h ⊕ Fin h) ⊕ Fin h) ⊕ Fin r) ⊕ Fin r) ⊕ Fin k) ⊕ Fin k) ⊕ Fin k) where
  toFun
    | .cut j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))))
    | .cutL j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))
    | .cutR j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))
    | .selL m => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))
    | .selR m => Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))
    | .portL i => Sum.inl (Sum.inl (Sum.inr i))
    | .portR i => Sum.inl (Sum.inr i)
    | .freeL i => Sum.inr i
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))) => .cut j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))) => .cutL j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) => .cutR j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))) => .selL m
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr m))) => .selR m
    | Sum.inl (Sum.inl (Sum.inr i)) => .portL i
    | Sum.inl (Sum.inr i) => .portR i
    | Sum.inr i => .freeL i
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ((((((j | j) | j) | m) | m) | i) | i) | i <;> rfl

private instance vertFintype (k h r : Nat) : Fintype (Vert k h r) :=
  Fintype.ofEquiv _ (vertEquivSum k h r).symm

private def vInD {k h r : Nat} : Vert k h r → Bool
  | .cut _ => true
  | _ => false

private def vInA {k h r : Nat} : Vert k h r → Bool
  | .cutL _ | .selL _ | .portL _ | .freeL _ => true
  | _ => false

private def vWeight {k h r : Nat} : Vert k h r → Nat
  | .cut _ => 2
  | .cutL _ | .cutR _ | .selL _ | .selR _ => 1
  | .portL _ | .portR _ | .freeL _ => 0

private def vAdj {k h r : Nat} (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool) :
    Vert k h r → Vert k h r → Prop
  | .cut j, .cutL j' => j = j'
  | .cut j, .cutR j' => j = j'
  | .selL m1, .selL m2 => m1 ≠ m2
  | .selR m1, .selR m2 => m1 ≠ m2
  | .selL m, .cut j => u m j = true
  | .selL m, .cutL j => u m j = false
  | .selR m, .cut j => u m j = true
  | .selR m, .cutR j => u m j = false
  | .selL m, .portL i => i ∈ s m
  | .selR m, .portR i => i ∈ s m
  | .selL m, .freeL i => i ∉ s m
  | _, _ => False

private lemma vAdj_cut_sep {k h r : Nat} (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool)
    (x y : Vert k h r) (hadj : vAdj s u x y) (hx : vInD x = false) (hy : vInD y = false) :
    vInA x = vInA y := by
  cases x <;> cases y <;> simp [vAdj, vInD, vInA] at hadj hx hy ⊢

private lemma vSum_split {k h r : Nat} (C : Finset (Vert k h r)) :
    C.sum vWeight =
      (∑ j : Fin h,
        ((if Vert.cut j ∈ C then 2 else 0) +
         (if Vert.cutL j ∈ C then 1 else 0) +
         (if Vert.cutR j ∈ C then 1 else 0))) +
      (∑ m : Fin r, if Vert.selL m ∈ C then 1 else 0) +
      (∑ m : Fin r, if Vert.selR m ∈ C then 1 else 0) := by
  have h1 : C.sum vWeight = ∑ v : Vert k h r, if v ∈ C then vWeight v else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [h1]
  rw [← Equiv.sum_comp (vertEquivSum k h r).symm]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h0L : (∑ x : Fin k, if (vertEquivSum k h r).symm (Sum.inl (Sum.inl (Sum.inr x))) ∈ C then
      vWeight ((vertEquivSum k h r).symm (Sum.inl (Sum.inl (Sum.inr x)))) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by split_ifs <;> rfl)
  have h0R : (∑ x : Fin k, if (vertEquivSum k h r).symm (Sum.inl (Sum.inr x)) ∈ C then
      vWeight ((vertEquivSum k h r).symm (Sum.inl (Sum.inr x))) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by split_ifs <;> rfl)
  have h0F : (∑ x : Fin k, if (vertEquivSum k h r).symm (Sum.inr x) ∈ C then
      vWeight ((vertEquivSum k h r).symm (Sum.inr x)) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by split_ifs <;> rfl)
  rw [h0L, h0R, h0F, add_zero, add_zero, add_zero]
  rfl

private lemma clique_sum_ge {r : Nat} (P : Fin r → Prop) [DecidablePred P]
    (hclique : ∀ m1 m2 : Fin r, m1 ≠ m2 → P m1 ∨ P m2) :
    r - 1 ≤ ∑ m : Fin r, if P m then 1 else 0 := by
  have hmiss : (Finset.univ.filter (fun m : Fin r => ¬ P m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro m1 hm1 m2 hm2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
    by_contra hne
    rcases hclique m1 m2 hne with h1 | h2
    · exact hm1 h1
    · exact hm2 h2
  have hsum : (∑ m : Fin r, if P m then 1 else 0) =
      (Finset.univ.filter (fun m : Fin r => P m)).card := by
    simp [Finset.sum_boole]
  have htot :
      (Finset.univ.filter (fun m : Fin r => P m)).card +
      (Finset.univ.filter (fun m : Fin r => ¬ P m)).card = r := by
    have hdisj : Disjoint (Finset.univ.filter (fun m : Fin r => P m))
        (Finset.univ.filter (fun m : Fin r => ¬ P m)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : Finset.univ.filter (fun m : Fin r => P m) ∪
        Finset.univ.filter (fun m : Fin r => ¬ P m) = Finset.univ := by
      ext m
      simp [Classical.em]
    rw [hu]
    simp
  omega

private lemma clique_sum_eq_iff {r : Nat} (hr : 1 ≤ r) (P : Fin r → Prop) [DecidablePred P]
    (_hclique : ∀ m1 m2 : Fin r, m1 ≠ m2 → P m1 ∨ P m2) :
    (∑ m : Fin r, if P m then 1 else 0) = r - 1 ↔ ∃ m0 : Fin r, ∀ m, P m ↔ m ≠ m0 := by
  have hsum : (∑ m : Fin r, if P m then 1 else 0) =
      (Finset.univ.filter (fun m : Fin r => P m)).card := by
    simp [Finset.sum_boole]
  have htot :
      (Finset.univ.filter (fun m : Fin r => P m)).card +
      (Finset.univ.filter (fun m : Fin r => ¬ P m)).card = r := by
    have hdisj : Disjoint (Finset.univ.filter (fun m : Fin r => P m))
        (Finset.univ.filter (fun m : Fin r => ¬ P m)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : Finset.univ.filter (fun m : Fin r => P m) ∪
        Finset.univ.filter (fun m : Fin r => ¬ P m) = Finset.univ := by
      ext m
      simp [Classical.em]
    rw [hu]
    simp
  rw [hsum]
  constructor
  · intro heq
    have hmiss : (Finset.univ.filter (fun m : Fin r => ¬ P m)).card = 1 := by omega
    rcases Finset.card_eq_one.mp hmiss with ⟨m0, hm0⟩
    refine ⟨m0, ?_⟩
    intro m
    have hmem : ¬ P m ↔ m = m0 := by
      have := congrArg (fun t => m ∈ t) hm0
      simpa using this
    tauto
  · rintro ⟨m0, hm0⟩
    have hmiss : Finset.univ.filter (fun m : Fin r => ¬ P m) = {m0} := by
      ext m
      simp [hm0 m]
    have hcard : (Finset.univ.filter (fun m : Fin r => ¬ P m)).card = 1 := by
      rw [hmiss]
      simp
    omega

private noncomputable def buildCover {k h r : Nat}
    (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool)
    (X Y : Finset (Fin k)) (m : Fin r) (F : Finset (Fin k)) : Finset (Vert k h r) :=
  Finset.univ.filter (fun v =>
    match v with
    | .cut j => u m j = true
    | .cutL j => u m j = false
    | .cutR j => u m j = false
    | .selL m' => m' ≠ m
    | .selR m' => m' ≠ m
    | .portL i => i ∈ X
    | .portR i => i ∈ Y
    | .freeL i => i ∉ s m ∨ i ∈ F)

private lemma mem_buildCover {k h r : Nat}
    (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool)
    (X Y : Finset (Fin k)) (m : Fin r) (F : Finset (Fin k)) :
    (∀ j, Vert.cut j ∈ buildCover s u X Y m F ↔ u m j = true) ∧
    (∀ j, Vert.cutL j ∈ buildCover s u X Y m F ↔ u m j = false) ∧
    (∀ j, Vert.cutR j ∈ buildCover s u X Y m F ↔ u m j = false) ∧
    (∀ m', Vert.selL m' ∈ buildCover s u X Y m F ↔ m' ≠ m) ∧
    (∀ m', Vert.selR m' ∈ buildCover s u X Y m F ↔ m' ≠ m) ∧
    (∀ i, Vert.portL i ∈ buildCover s u X Y m F ↔ i ∈ X) ∧
    (∀ i, Vert.portR i ∈ buildCover s u X Y m F ↔ i ∈ Y) ∧
    (∀ i, Vert.freeL i ∈ buildCover s u X Y m F ↔ i ∉ s m ∨ i ∈ F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> simp [buildCover]

private lemma buildCover_valid {k h r : Nat} (hr : 1 ≤ r)
    (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool)
    (X Y : Finset (Fin k)) (m : Fin r) (F : Finset (Fin k))
    (hsX : s m ⊆ X) (hsY : s m ⊆ Y) :
    (∀ x y : Vert k h r, vAdj s u x y →
      x ∈ buildCover s u X Y m F ∨ y ∈ buildCover s u X Y m F) ∧
    (buildCover s u X Y m F).sum vWeight = 2 * h + (r - 1) + (r - 1) := by
  have hm := mem_buildCover s u X Y m F
  constructor
  · intro x y hadj
    rcases x with j | j | j | m1 | m1 | i | i | i <;>
      rcases y with j' | j' | j' | m2 | m2 | i' | i' | i' <;>
      simp only [vAdj] at hadj
    · subst hadj
      rw [hm.1, hm.2.1]
      cases u m j <;> simp
    · subst hadj
      rw [hm.1, hm.2.2.1]
      cases u m j <;> simp
    · rw [hm.2.2.2.1, hm.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hadj
      · left; exact heq
    · rw [hm.2.2.2.1, hm.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hadj
      · left; exact heq
    · rw [hm.2.2.2.1, hm.2.2.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact Ne.symm hadj
      · left; exact heq
    · rw [hm.2.2.2.1, hm.2.2.2.2.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hsX hadj
      · left; exact heq
    · rw [hm.2.2.2.1, hm.2.2.2.2.2.2.2]
      by_cases heq : m1 = m
      · right; subst heq; exact Or.inl hadj
      · left; exact heq
    · rw [hm.2.2.2.2.1, hm.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hadj
      · left; exact heq
    · rw [hm.2.2.2.2.1, hm.2.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hadj
      · left; exact heq
    · rw [hm.2.2.2.2.1, hm.2.2.2.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact Ne.symm hadj
      · left; exact heq
    · rw [hm.2.2.2.2.1, hm.2.2.2.2.2.2.1]
      by_cases heq : m1 = m
      · right; subst heq; exact hsY hadj
      · left; exact heq
  · rw [vSum_split]
    have h1 :
        (∑ j : Fin h,
          ((if Vert.cut j ∈ buildCover s u X Y m F then 2 else 0) +
           (if Vert.cutL j ∈ buildCover s u X Y m F then 1 else 0) +
           (if Vert.cutR j ∈ buildCover s u X Y m F then 1 else 0))) = 2 * h := by
      have hterm : ∀ j : Fin h,
          ((if Vert.cut j ∈ buildCover s u X Y m F then 2 else 0) +
           (if Vert.cutL j ∈ buildCover s u X Y m F then 1 else 0) +
           (if Vert.cutR j ∈ buildCover s u X Y m F then 1 else 0)) = 2 := by
        intro j
        simp only [hm.1 j, hm.2.1 j, hm.2.2.1 j]
        cases u m j <;> simp
      simp [hterm, Nat.mul_comm]
    have h2 : (∑ m' : Fin r, if Vert.selL m' ∈ buildCover s u X Y m F then 1 else 0) = r - 1 := by
      have hcl : ∀ m1 m2 : Fin r, m1 ≠ m2 →
          Vert.selL m1 ∈ buildCover s u X Y m F ∨ Vert.selL m2 ∈ buildCover s u X Y m F := by
        intro m1 m2 hne
        rw [hm.2.2.2.1, hm.2.2.2.1]
        by_cases h1 : m1 = m
        · right; subst h1; exact Ne.symm hne
        · left; exact h1
      exact (clique_sum_eq_iff hr _ hcl).mpr ⟨m, hm.2.2.2.1⟩
    have h3 : (∑ m' : Fin r, if Vert.selR m' ∈ buildCover s u X Y m F then 1 else 0) = r - 1 := by
      have hcl : ∀ m1 m2 : Fin r, m1 ≠ m2 →
          Vert.selR m1 ∈ buildCover s u X Y m F ∨ Vert.selR m2 ∈ buildCover s u X Y m F := by
        intro m1 m2 hne
        rw [hm.2.2.2.2.1, hm.2.2.2.2.1]
        by_cases h1 : m1 = m
        · right; subst h1; exact Ne.symm hne
        · left; exact h1
      exact (clique_sum_eq_iff hr _ hcl).mpr ⟨m, hm.2.2.2.2.1⟩
    rw [h1, h2, h3]

private lemma upper_bound_vert (k h r : Nat) (hr : 1 ≤ r)
    (s : Fin r → Finset (Fin k)) (u : Fin r → Fin h → Bool) (hu_inj : Function.Injective u) :
    let K := 2 * h + (r - 1) + (r - 1)
    (∀ C : Finset (Vert k h r), (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) → K ≤ C.sum vWeight) ∧
    (∃ C : Finset (Vert k h r), (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) ∧ C.sum vWeight = K) ∧
    (∀ X Y : Finset (Fin k),
      (Finset.univ.filter (fun C : Finset (Vert k h r) =>
        (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) ∧ C.sum vWeight = K ∧
        (∀ i, i ∈ X ↔ Vert.portL i ∈ C) ∧ (∀ i, i ∈ Y ↔ Vert.portR i ∈ C))).card =
      ∑ m ∈ Finset.univ.filter (fun m : Fin r => s m ⊆ X ∧ s m ⊆ Y), 2 ^ (s m).card) := by
  intro K
  have hge_term : ∀ (C : Finset (Vert k h r)),
      (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) →
      (∀ j : Fin h, 2 ≤
        ((if Vert.cut j ∈ C then 2 else 0) +
         (if Vert.cutL j ∈ C then 1 else 0) +
         (if Vert.cutR j ∈ C then 1 else 0))) ∧
      r - 1 ≤ (∑ m : Fin r, if Vert.selL m ∈ C then 1 else 0) ∧
      r - 1 ≤ (∑ m : Fin r, if Vert.selR m ∈ C then 1 else 0) := by
    intro C hC
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h1 := hC (.cut j) (.cutL j) (by simp [vAdj])
      have h2 := hC (.cut j) (.cutR j) (by simp [vAdj])
      by_cases hc : Vert.cut j ∈ C
      · simp only [hc, ↓reduceIte]; omega
      · rcases h1 with h | hL; · exact absurd h hc
        rcases h2 with h | hR; · exact absurd h hc
        simp [hc, hL, hR]
    · exact clique_sum_ge (fun m => Vert.selL m ∈ C)
        (fun m1 m2 hne => hC (.selL m1) (.selL m2) (by simp [vAdj, hne]))
    · exact clique_sum_ge (fun m => Vert.selR m ∈ C)
        (fun m1 m2 hne => hC (.selR m1) (.selR m2) (by simp [vAdj, hne]))
  have hmin : ∀ C : Finset (Vert k h r), (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) → K ≤ C.sum vWeight := by
    intro C hC
    rw [vSum_split C]
    rcases hge_term C hC with ⟨hj, hL, hR⟩
    have hsumj : 2 * h ≤ ∑ j : Fin h,
        ((if Vert.cut j ∈ C then 2 else 0) +
         (if Vert.cutL j ∈ C then 1 else 0) +
         (if Vert.cutR j ∈ C then 1 else 0)) := by
      calc 2 * h = ∑ _j : Fin h, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hj j)
    dsimp [K]
    omega
  refine ⟨hmin, ?_, ?_⟩
  · let m0 : Fin r := ⟨0, hr⟩
    refine ⟨buildCover s u Finset.univ Finset.univ m0 ∅,
      buildCover_valid hr s u Finset.univ Finset.univ m0 ∅
        (Finset.subset_univ _) (Finset.subset_univ _)⟩
  · intro X Y
    let Mset := Finset.univ.filter (fun m : Fin r => s m ⊆ X ∧ s m ⊆ Y)
    let pairs := Mset.sigma (fun m => (s m).powerset)
    have hpairs_card : pairs.card = ∑ m ∈ Mset, 2 ^ (s m).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl ?_
      intro m _
      exact Finset.card_powerset (s m)
    rw [← hpairs_card]
    symm
    refine Finset.card_bij (fun p _ => buildCover s u X Y p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hm, hF⟩
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hv := buildCover_valid hr s u X Y p.1 p.2 hm.1 hm.2
      have hmem := mem_buildCover s u X Y p.1 p.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2, ?_, ?_⟩
      · intro i; exact (hmem.2.2.2.2.2.1 i).symm
      · intro i; exact (hmem.2.2.2.2.2.2.1 i).symm
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_sigma] at hp1 hp2
      have hm1 : Vert.selL p1.1 ∉ buildCover s u X Y p1.1 p1.2 := by
        simp [(mem_buildCover s u X Y p1.1 p1.2).2.2.2.1]
      rw [heq] at hm1
      have hmeq : p1.1 = p2.1 := by
        have h := (mem_buildCover s u X Y p2.1 p2.2).2.2.2.1 p1.1
        by_contra hne
        exact hm1 (h.mpr hne)
      rcases p1 with ⟨m1, F1⟩
      rcases p2 with ⟨m2, F2⟩
      dsimp at hmeq heq hp1 hp2
      subst hmeq
      congr 1
      ext i
      have hF1 : F1 ⊆ s m1 := Finset.mem_powerset.mp hp1.2
      have hF2 : F2 ⊆ s m1 := Finset.mem_powerset.mp hp2.2
      by_cases hi : i ∈ s m1
      · have := congrArg (fun C => Vert.freeL i ∈ C) heq
        rw [(mem_buildCover s u X Y m1 F1).2.2.2.2.2.2.2 i,
          (mem_buildCover s u X Y m1 F2).2.2.2.2.2.2.2 i] at this
        simpa [hi] using this
      · constructor
        · intro h; exact absurd (hF1 h) hi
        · intro h; exact absurd (hF2 h) hi
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨hCcov, hCw, hCX, hCY⟩
      rcases hge_term C hCcov with ⟨hj_ge, hL_ge, hR_ge⟩
      have hsumj_ge : 2 * h ≤ ∑ j : Fin h,
          ((if Vert.cut j ∈ C then 2 else 0) +
           (if Vert.cutL j ∈ C then 1 else 0) +
           (if Vert.cutR j ∈ C then 1 else 0)) := by
        calc 2 * h = ∑ _j : Fin h, 2 := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun j _ => hj_ge j)
      rw [vSum_split C] at hCw
      have hsumj_eq :
          (∑ _j : Fin h, 2) =
          (∑ j : Fin h,
            ((if Vert.cut j ∈ C then 2 else 0) +
             (if Vert.cutL j ∈ C then 1 else 0) +
             (if Vert.cutR j ∈ C then 1 else 0))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        dsimp [K] at hCw
        omega
      have hL_eq : (∑ m : Fin r, if Vert.selL m ∈ C then 1 else 0) = r - 1 := by
        dsimp [K] at hCw
        omega
      have hR_eq : (∑ m : Fin r, if Vert.selR m ∈ C then 1 else 0) = r - 1 := by
        dsimp [K] at hCw
        omega
      have hj_eq : ∀ j : Fin h,
          ((if Vert.cut j ∈ C then 2 else 0) +
           (if Vert.cutL j ∈ C then 1 else 0) +
           (if Vert.cutR j ∈ C then 1 else 0)) = 2 := by
        have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hj_ge j)).mp hsumj_eq
        intro j
        exact (hall j (Finset.mem_univ j)).symm
      have htwin : ∀ j : Fin h,
          (Vert.cutL j ∈ C ↔ Vert.cut j ∉ C) ∧ (Vert.cutR j ∈ C ↔ Vert.cut j ∉ C) := by
        intro j
        have h1 := hCcov (.cut j) (.cutL j) (by simp [vAdj])
        have h2 := hCcov (.cut j) (.cutR j) (by simp [vAdj])
        have heq := hj_eq j
        by_cases hc : Vert.cut j ∈ C <;> by_cases hL : Vert.cutL j ∈ C <;>
          by_cases hR : Vert.cutR j ∈ C <;> simp_all
      rcases (clique_sum_eq_iff hr (fun m => Vert.selL m ∈ C)
        (fun m1 m2 hne => hCcov (.selL m1) (.selL m2) (by simp [vAdj, hne]))).mp hL_eq with ⟨mL, hmL⟩
      rcases (clique_sum_eq_iff hr (fun m => Vert.selR m ∈ C)
        (fun m1 m2 hne => hCcov (.selR m1) (.selR m2) (by simp [vAdj, hne]))).mp hR_eq with ⟨mR, hmR⟩
      have hmL_out : Vert.selL mL ∉ C := by simp [hmL mL]
      have hmR_out : Vert.selR mR ∉ C := by simp [hmR mR]
      have hcutL : ∀ j : Fin h, Vert.cut j ∈ C ↔ u mL j = true := by
        intro j
        cases hu : u mL j
        · have hadj : vAdj s u (.selL mL) (.cutL j) := by simp [vAdj, hu]
          have hCL : Vert.cutL j ∈ C := (hCcov _ _ hadj).resolve_left hmL_out
          have hnot : Vert.cut j ∉ C := (htwin j).1.mp hCL
          simp [hnot]
        · have hadj : vAdj s u (.selL mL) (.cut j) := by simp [vAdj, hu]
          have hCcut : Vert.cut j ∈ C := (hCcov _ _ hadj).resolve_left hmL_out
          simp [hCcut]
      have hcutR : ∀ j : Fin h, Vert.cut j ∈ C ↔ u mR j = true := by
        intro j
        cases hu : u mR j
        · have hadj : vAdj s u (.selR mR) (.cutR j) := by simp [vAdj, hu]
          have hCR : Vert.cutR j ∈ C := (hCcov _ _ hadj).resolve_left hmR_out
          have hnot : Vert.cut j ∉ C := (htwin j).2.mp hCR
          simp [hnot]
        · have hadj : vAdj s u (.selR mR) (.cut j) := by simp [vAdj, hu]
          have hCcut : Vert.cut j ∈ C := (hCcov _ _ hadj).resolve_left hmR_out
          simp [hCcut]
      have hmLR : mL = mR := by
        apply hu_inj
        funext j
        have hiff : u mL j = true ↔ u mR j = true := (hcutL j).symm.trans (hcutR j)
        cases h1 : u mL j <;> cases h2 : u mR j <;> simp_all
      subst hmLR
      have hsX : s mL ⊆ X := by
        intro i hi
        have hpi : Vert.portL i ∈ C := (hCcov (.selL mL) (.portL i) (by simp [vAdj, hi])).resolve_left hmL_out
        exact (hCX i).mpr hpi
      have hsY : s mL ⊆ Y := by
        intro i hi
        have hqi : Vert.portR i ∈ C := (hCcov (.selR mL) (.portR i) (by simp [vAdj, hi])).resolve_left hmR_out
        exact (hCY i).mpr hqi
      let F : Finset (Fin k) := (s mL).filter (fun i => Vert.freeL i ∈ C)
      refine ⟨⟨mL, F⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsX, hsY⟩,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      · have hmem := mem_buildCover s u X Y mL F
        ext v
        cases v with
        | cut j => rw [hmem.1, hcutL j]
        | cutL j =>
            rw [hmem.2.1, (htwin j).1, hcutL j]
            cases u mL j <;> simp
        | cutR j =>
            rw [hmem.2.2.1, (htwin j).2, hcutL j]
            cases u mL j <;> simp
        | selL m' => rw [hmem.2.2.2.1, hmL m']
        | selR m' => rw [hmem.2.2.2.2.1, hmR m']
        | portL i => rw [hmem.2.2.2.2.2.1, hCX i]
        | portR i => rw [hmem.2.2.2.2.2.2.1, hCY i]
        | freeL i =>
            rw [hmem.2.2.2.2.2.2.2]
            by_cases hi : i ∈ s mL
            · simp [F, hi]
            · have hfi : Vert.freeL i ∈ C :=
                (hCcov (.selL mL) (.freeL i) (by simp [vAdj, hi])).resolve_left hmL_out
              simp [hi, hfi]

private lemma upper_bound (k h M : Nat) (hM : 2 ≤ M)
    (hrle : (if M = 2 ^ Nat.log2 M then
      (Finset.univ.filter (fun S : Finset (Fin k) => S.card < Nat.log2 M)).card
    else 2 ^ k) ≤ 2 ^ h) :
    ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
      (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
      D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
      let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X Y : Finset (Fin k), ((Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card) % M =
        3 ^ (X ∩ Y).card % M := by
  let e := Nat.log2 M
  have he1 : 1 ≤ e := log2_ge_one hM
  let surv : Finset (Finset (Fin k)) :=
    if M = 2 ^ e then Finset.univ.filter (fun S : Finset (Fin k) => S.card < e) else Finset.univ
  let r := surv.card
  have hr_eq : r = if M = 2 ^ e then
      (Finset.univ.filter (fun S : Finset (Fin k) => S.card < e)).card else 2 ^ k := by
    dsimp [r, surv]
    by_cases hpow : M = 2 ^ e
    · simp [hpow]
    · simp [hpow]
  have hr_le : r ≤ 2 ^ h := by rw [hr_eq]; exact hrle
  have h0_surv : (∅ : Finset (Fin k)) ∈ surv := by
    dsimp [surv]
    by_cases hpow : M = 2 ^ e
    · simp only [hpow, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_empty]
      omega
    · simp [hpow]
  have hr1 : 1 ≤ r := Finset.card_pos.mpr ⟨∅, h0_surv⟩
  have hcard_surv : Fintype.card { S : Finset (Fin k) // S ∈ surv } = r := Fintype.card_coe surv
  let sEquiv : Fin r ≃ { S : Finset (Fin k) // S ∈ surv } :=
    (Fintype.equivFinOfCardEq hcard_surv).symm
  let s : Fin r → Finset (Fin k) := fun m => (sEquiv m).1
  let u : Fin r → Fin h → Bool := fun m j => m.val.testBit j.val
  have hu_inj : Function.Injective u := by
    intro m1 m2 heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < h
    · exact congrFun heq ⟨j, hj⟩
    · have hle : 2 ^ h ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : m1.val < 2 ^ j := lt_of_lt_of_le (lt_of_lt_of_le m1.isLt hr_le) hle
      have h2 : m2.val < 2 ^ j := lt_of_lt_of_le (lt_of_lt_of_le m2.isLt hr_le) hle
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  obtain ⟨n, ⟨eV⟩⟩ : ∃ n : Nat, Nonempty (Vert k h r ≃ Fin n) :=
    ⟨Fintype.card (Vert k h r), ⟨Fintype.equivFin (Vert k h r)⟩⟩
  let K := 2 * h + (r - 1) + (r - 1)
  let G : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun pair : Fin n × Fin n => vAdj s u (eV.symm pair.1) (eV.symm pair.2))
  let w : Fin n → Nat := fun x => vWeight (eV.symm x)
  let D : Finset (Fin n) := Finset.univ.filter (fun x => vInD (eV.symm x) = true)
  let A : Finset (Fin n) := Finset.univ.filter (fun x => vInA (eV.symm x) = true)
  let I : Finset (Fin n) := ∅
  let O : Finset (Fin n) := ∅
  let p : Fin k → Fin n := fun i => eV (.portL i)
  let q : Fin k → Fin n := fun i => eV (.portR i)
  have hD_card : D.card ≤ h := by
    have heq : D = Finset.univ.image (fun j : Fin h => eV (.cut j)) := by
      ext x
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        cases hv : eV.symm x with
        | cut j =>
            refine ⟨j, ?_⟩
            simpa using (congrArg eV hv).symm
        | cutL _ | cutR _ | selL _ | selR _ | portL _ | portR _ | freeL _ =>
            simp [hv, vInD] at hx
      · rintro ⟨j, rfl⟩
        simp [vInD]
    rw [heq]
    calc (Finset.univ.image (fun j : Fin h => eV (.cut j))).card
        ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_image_le
      _ = h := by simp
  have hp_inj : Function.Injective p := by
    intro i1 i2 heq
    have := eV.injective heq
    cases this
    rfl
  have hq_inj : Function.Injective q := by
    intro i1 i2 heq
    have := eV.injective heq
    cases this
    rfl
  have hpA : ∀ i, p i ∈ A ∧ p i ∉ D := by
    intro i
    simp only [p, A, D, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    simp [vInA, vInD]
  have hqA : ∀ i, q i ∉ A ∧ q i ∉ D := by
    intro i
    simp only [q, A, D, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    simp [vInA, vInD]
  have hcut : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ A ↔ edge.2 ∈ A) := by
    intro edge hedge h1 h2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hedge
    simp only [D, A, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h1 h2 ⊢
    rw [vAdj_cut_sep s u _ _ hedge h1 h2]
  have htrans_cov : ∀ C : Finset (Vert k h r),
      (∀ edge ∈ G, edge.1 ∈ C.map eV.toEmbedding ∨ edge.2 ∈ C.map eV.toEmbedding) ↔
      (∀ x y : Vert k h r, vAdj s u x y → x ∈ C ∨ y ∈ C) := by
    intro C
    constructor
    · intro h x y hxy
      have hmem : (eV x, eV y) ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hxy
      rcases h (eV x, eV y) hmem with h1 | h2
      · left
        rcases Finset.mem_map.mp h1 with ⟨z, hz, heqz⟩
        exact eV.injective heqz ▸ hz
      · right
        rcases Finset.mem_map.mp h2 with ⟨z, hz, heqz⟩
        exact eV.injective heqz ▸ hz
    · intro h edge hedge
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hedge
      rcases h (eV.symm edge.1) (eV.symm edge.2) hedge with h1 | h2
      · left
        refine Finset.mem_map.mpr ⟨eV.symm edge.1, h1, ?_⟩
        simp
      · right
        refine Finset.mem_map.mpr ⟨eV.symm edge.2, h2, ?_⟩
        simp
  have htrans_sum : ∀ C : Finset (Vert k h r), (C.map eV.toEmbedding).sum w = C.sum vWeight := by
    intro C
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl ?_
    intro x _
    simp
  rcases upper_bound_vert k h r hr1 s u hu_inj with ⟨hv_min, ⟨Cv, hCv_cov, hCv_sum⟩, hv_cnt⟩
  refine ⟨n, K, G, w, D, A, I, O, p, q, hD_card, hp_inj, hq_inj, hpA, hqA, hcut, ?_, ?_, ?_⟩
  · exact ⟨Cv.map eV.toEmbedding, (htrans_cov Cv).mpr hCv_cov, by rw [htrans_sum, hCv_sum]⟩
  · intro C hC
    let Cv' : Finset (Vert k h r) := C.map eV.symm.toEmbedding
    have hCeq : C = Cv'.map eV.toEmbedding := by
      ext x
      simp [Cv']
    rw [hCeq] at hC ⊢
    rw [htrans_sum]
    exact hv_min Cv' ((htrans_cov Cv').mp hC)
  · intro X Y
    have hbij :
        (Finset.univ.filter (fun C : Finset (Fin n) =>
          (∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card =
        (Finset.univ.filter (fun C : Finset (Vert k h r) =>
          (∀ x y, vAdj s u x y → x ∈ C ∨ y ∈ C) ∧ C.sum vWeight = K ∧
          (∀ i, i ∈ X ↔ Vert.portL i ∈ C) ∧ (∀ i, i ∈ Y ↔ Vert.portR i ∈ C))).card := by
      refine Finset.card_bij (fun C _ => C.map eV.symm.toEmbedding) ?_ ?_ ?_
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
        let Cv' := C.map eV.symm.toEmbedding
        have hCeq : C = Cv'.map eV.toEmbedding := by ext x; simp [Cv']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · exact (htrans_cov Cv').mp (hCeq ▸ hC.1)
        · rw [← htrans_sum Cv', ← hCeq]; exact hC.2.1
        · intro i; simp [hC.2.2.2.2.1 i, p]
        · intro i; simp [hC.2.2.2.2.2 i, q]
      · intro C1 _ C2 _ heq
        ext x
        have := congrArg (fun t => eV.symm x ∈ t) heq
        simpa using this
      · intro Cv' hCv'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCv'
        refine ⟨Cv'.map eV.toEmbedding, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htrans_cov Cv').mpr hCv'.1,
            by rw [htrans_sum, hCv'.2.1], by simp [I], by simp [O], ?_, ?_⟩
          · intro i; simp [p, hCv'.2.2.1 i]
          · intro i; simp [q, hCv'.2.2.2 i]
        · ext v
          simp
    rw [hbij, hv_cnt X Y]
    have hsum_surv :
        ∑ m ∈ Finset.univ.filter (fun m : Fin r => s m ⊆ X ∧ s m ⊆ Y), 2 ^ (s m).card =
        ∑ S ∈ surv.filter (fun S => S ⊆ X ∩ Y), 2 ^ S.card := by
      refine Finset.sum_bij (fun m _ => s m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_filter.mpr ⟨(sEquiv m).2, Finset.subset_inter hm.1 hm.2⟩
      · intro m1 _ m2 _ heq
        exact sEquiv.injective (Subtype.ext heq)
      · intro S hS
        simp only [Finset.mem_filter, Finset.subset_inter_iff] at hS
        refine ⟨sEquiv.symm ⟨S, hS.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Equiv.apply_symm_apply]
          exact hS.2
        · simp [s]
      · intro m _
        rfl
    rw [hsum_surv, ← sum_pow_two_powerset (X ∩ Y)]
    by_cases hpow : M = 2 ^ e
    · have hpart :
          (∑ S ∈ (X ∩ Y).powerset, 2 ^ S.card) =
          (∑ S ∈ (X ∩ Y).powerset.filter (fun S => S.card < e), 2 ^ S.card) +
          (∑ S ∈ (X ∩ Y).powerset.filter (fun S => ¬ S.card < e), 2 ^ S.card) :=
        (Finset.sum_filter_add_sum_filter_not (X ∩ Y).powerset (fun S => S.card < e) _).symm
      have hfilteq :
          surv.filter (fun S => S ⊆ X ∩ Y) = (X ∩ Y).powerset.filter (fun S => S.card < e) := by
        ext S
        simp [surv, hpow, and_comm]
      have hdiv : M ∣ ∑ S ∈ (X ∩ Y).powerset.filter (fun S => ¬ S.card < e), 2 ^ S.card := by
        refine Finset.dvd_sum ?_
        intro S hS
        simp only [Finset.mem_filter] at hS
        rw [hpow]
        exact Nat.pow_dvd_pow 2 (by omega)
      rw [hpart, hfilteq]
      rcases hdiv with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]
    · have hfilteq : surv.filter (fun S => S ⊆ X ∩ Y) = (X ∩ Y).powerset := by
        ext S
        simp [surv, hpow]
      rw [hfilteq]

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k h M : Nat), 2 ≤ M →
    let B := Finset (Fin k)
    let V := Fin k × Fin 8
    let edge := fun (C : Finset V) (i : Fin k) (x y : Fin 8) =>
      (i,x) ∈ C ∨ (i,y) ∈ C
    let physical := fun (C : Finset V) (X Y : B) =>
      (∀ i, edge C i 0 1 ∧ edge C i 2 3 ∧ edge C i 4 5 ∧ edge C i 6 7 ∧
        edge C i 0 4 ∧ edge C i 2 4 ∧ edge C i 5 6) ∧
      (∀ i, i ∈ X ↔ (i,0) ∈ C) ∧ (∀ i, i ∈ Y ↔ (i,2) ∈ C)
    let value := fun (X Y : B) => 3 ^ (X ∩ Y).card
    let possible :=
      ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
        (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
        D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
        (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
        (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
        let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
        ∀ X Y : B, ((Finset.univ.filter (fun C : Finset (Fin n) =>
          cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
          (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card) % M =
          value X Y % M
    let e := Nat.log2 M
    let r := if M = 2 ^ e then (Finset.univ.filter (fun S : B => S.card < e)).card else 2 ^ k
    (∀ X Y : B, (∀ C, physical C X Y → 4*k ≤ C.card) ∧
      (Finset.univ.filter (fun C : Finset V => physical C X Y ∧ C.card = 4*k)).card =
        value X Y) ∧ (possible ↔ r ≤ 2 ^ h) := by
  intro k h M hM
  dsimp only
  refine ⟨fun X Y => ?_, ?_⟩
  · have hp := part1 k X Y
    refine ⟨hp.1, ?_⟩
    convert hp.2
  · constructor
    · rintro ⟨n, K, G, w, D, A, I, O, p, q, hD, _, _, hpA, hqA, hcut, _, hmin, hcnt⟩
      have hlb := lower_bound k h M hM n K G w D A I O p q hD hpA hqA hcut hmin (fun X Y => by
        convert hcnt X Y)
      split_ifs at hlb ⊢ with h1
      · convert hlb
      · exact hlb
    · intro hrle
      have hrle' : (if M = 2 ^ Nat.log2 M then
          (Finset.univ.filter (fun S : Finset (Fin k) => S.card < Nat.log2 M)).card
        else 2 ^ k) ≤ 2 ^ h := by
        split_ifs at hrle ⊢ with h1
        · convert hrle
        · exact hrle
      have hub := upper_bound k h M hM hrle'
      rcases hub with ⟨n, K, G, w, D, A, I, O, p, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨n, K, G, w, D, A, I, O, p, q, h1, h2, h3, h4, h5, h6, h7, h8, fun X Y => ?_⟩
      convert h9 X Y

end PEqualNP.Outside.L_lib_1585_aux

theorem PEqualNP.Outside.L_lib_1585 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k h M : Nat), 2 ≤ M →
let B := Finset (Fin k)
let V := Fin k × Fin 8
let edge := fun (C : Finset V) (i : Fin k) (x y : Fin 8) =>
  (i,x) ∈ C ∨ (i,y) ∈ C
let physical := fun (C : Finset V) (X Y : B) =>
  (∀ i, edge C i 0 1 ∧ edge C i 2 3 ∧ edge C i 4 5 ∧ edge C i 6 7 ∧
    edge C i 0 4 ∧ edge C i 2 4 ∧ edge C i 5 6) ∧
  (∀ i, i ∈ X ↔ (i,0) ∈ C) ∧ (∀ i, i ∈ Y ↔ (i,2) ∈ C)
let value := fun (X Y : B) => 3 ^ (X ∩ Y).card
let possible :=
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
    ∀ X Y : B, ((Finset.univ.filter (fun C : Finset (Fin n) =>
      cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ i, i ∈ Y ↔ q i ∈ C))).card) % M =
      value X Y % M
let e := Nat.log2 M
let r := if M = 2 ^ e then (Finset.univ.filter (fun S : B => S.card < e)).card else 2 ^ k
(∀ X Y : B, (∀ C, physical C X Y → 4*k ≤ C.card) ∧
  (Finset.univ.filter (fun C : Finset V => physical C X Y ∧ C.card = 4*k)).card =
    value X Y) ∧ (possible ↔ r ≤ 2 ^ h) := by
  exact PEqualNP.Outside.L_lib_1585_aux.main

import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PEqualNP.Outside.L_pcx_500_aux

noncomputable def cfilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) s

theorem mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ cfilter p s ↔ x ∈ s ∧ p x := by
  unfold cfilter
  exact @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x

theorem cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    cfilter p s ⊆ s := by
  unfold cfilter
  exact @Finset.filter_subset α p (fun y => Classical.propDecidable (p y)) s

theorem cfilter_eq_filter {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    cfilter p s = s.filter p := by
  ext x
  simp [mem_cfilter]

noncomputable def degC {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) : Nat :=
  (cfilter (fun w => G.Adj v w) Finset.univ).card

noncomputable def DC {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  cfilter (fun v => 4 ≤ degC G v) Finset.univ

noncomputable def edgesInsideC {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  (DC G).sum (fun v => (cfilter (fun w => v < w ∧ G.Adj v w) (DC G)).card)

noncomputable def fixedTouchSet {n : Nat} (G : SimpleGraph (Fin n))
    (fixed : Fin n → Option (Fin 3)) : Finset (Fin n) :=
  cfilter (fun w => (fixed w).isSome = true ∧ ∃ v ∈ DC G, G.Adj w v) Finset.univ

noncomputable def fixedTouchC {n : Nat} (G : SimpleGraph (Fin n))
    (fixed : Fin n → Option (Fin 3)) : Nat :=
  (fixedTouchSet G fixed).card

def resGraph {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph {v : Fin n // v ∉ DC G} :=
  G.induce {v : Fin n | v ∉ DC G}

noncomputable def compOf {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) :=
  cfilter (fun v => ∃ hu : u ∉ DC G, ∃ hv : v ∉ DC G,
    (resGraph G).Reachable ⟨u, hu⟩ ⟨v, hv⟩) Finset.univ

theorem mem_compOf_self {n : Nat} (G : SimpleGraph (Fin n)) {u : Fin n} (hu : u ∉ DC G) :
    u ∈ compOf G u := by
  rw [compOf, mem_cfilter]
  exact ⟨Finset.mem_univ _, hu, hu, SimpleGraph.Reachable.refl _⟩

theorem compOf_subset_compl {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ∀ v ∈ compOf G u, v ∉ DC G := by
  intro v hv
  rcases (mem_cfilter.mp hv).2 with ⟨_, hvD, _⟩
  exact hvD

theorem compOf_eq_iff {n : Nat} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hu : u ∉ DC G) (hv : v ∉ DC G) :
    compOf G u = compOf G v ↔ (resGraph G).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · intro heq
    have hmem : v ∈ compOf G u := heq ▸ mem_compOf_self G hv
    rcases (mem_cfilter.mp hmem).2 with ⟨_, _, hreach⟩
    exact hreach
  · intro hreach
    ext w
    simp only [compOf, mem_cfilter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hw, h1⟩
      exact ⟨hv, hw, hreach.symm.trans h1⟩
    · rintro ⟨_, hw, h1⟩
      exact ⟨hu, hw, hreach.trans h1⟩

theorem compOf_mem_eq {n : Nat} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hv : v ∈ compOf G u) : compOf G v = compOf G u := by
  rcases (mem_cfilter.mp hv).2 with ⟨huD, hvD, hreach⟩
  exact (compOf_eq_iff G hvD huD).mpr hreach.symm

theorem compOf_adj_mem {n : Nat} (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (hv : v ∈ compOf G u) (hw : w ∉ DC G) (hadj : G.Adj v w) : w ∈ compOf G u := by
  rcases (mem_cfilter.mp hv).2 with ⟨huD, hvD, hreach⟩
  rw [compOf, mem_cfilter]
  refine ⟨Finset.mem_univ _, huD, hw, hreach.trans ?_⟩
  exact SimpleGraph.Adj.reachable hadj

theorem compOf_disjoint_of_ne {n : Nat} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hu : u ∉ DC G) (hv : v ∉ DC G) (hne : compOf G u ≠ compOf G v) :
    Disjoint (compOf G u) (compOf G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have h1 := compOf_mem_eq G hwu
  have h2 := compOf_mem_eq G hwv
  exact hne (h1.symm.trans h2)

theorem deg_eq_one_unique_nbr {n : Nat} (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (hdeg : degC G u = 1) (hv : G.Adj u v) (hw : G.Adj u w) : v = w := by
  let N := cfilter (fun z => G.Adj u z) Finset.univ
  have hcard : N.card = 1 := hdeg
  rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
  have hvz : v ∈ ({z} : Finset (Fin n)) := hz ▸ mem_cfilter.mpr ⟨Finset.mem_univ _, hv⟩
  have hwz : w ∈ ({z} : Finset (Fin n)) := hz ▸ mem_cfilter.mpr ⟨Finset.mem_univ _, hw⟩
  rw [Finset.mem_singleton] at hvz hwz
  exact hvz.trans hwz.symm

theorem deg_eq_one_not_mem_D {n : Nat} (G : SimpleGraph (Fin n)) {u : Fin n}
    (hdeg : degC G u = 1) : u ∉ DC G := by
  intro hD
  have h4 : 4 ≤ degC G u := (mem_cfilter.mp hD).2
  omega

theorem deg_lt_four_of_not_mem_D {n : Nat} (G : SimpleGraph (Fin n)) {u : Fin n}
    (hD : u ∉ DC G) : degC G u ≤ 3 := by
  by_contra hgt
  push Not at hgt
  exact hD (mem_cfilter.mpr ⟨Finset.mem_univ _, by omega⟩)

theorem connected_dir_edges_lower {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) :
    2 * (Fintype.card V - 1) ≤
      (cfilter (fun e : V × V => H.Adj e.1 e.2) Finset.univ).card := by
  have hstep : ∀ k : Nat, 1 ≤ k → k ≤ Fintype.card V →
      ∃ S : Finset V, S.card = k ∧
        2 * (k - 1) ≤ (cfilter (fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ H.Adj e.1 e.2) Finset.univ).card := by
    intro k
    induction k with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hle
      by_cases hk0 : k = 0
      · subst hk0
        rcases hconn.nonempty with ⟨v0⟩
        refine ⟨{v0}, Finset.card_singleton v0, by omega⟩
      · rcases ih (by omega) (by omega) with ⟨S, hScard, hSedge⟩
        have hSlt : S.card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ]
          omega
        have hex_out : ∃ y : V, y ∉ S := by
          by_contra hall
          push Not at hall
          have hSeq : S = Finset.univ := by
            ext z
            exact ⟨fun _ => Finset.mem_univ _, fun _ => hall z⟩
          rw [hSeq] at hSlt
          omega
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨x0, hx0⟩
        rcases hex_out with ⟨y0, hy0⟩
        have hcross : ∃ u ∈ S, ∃ w ∉ S, H.Adj u w := by
          rcases hconn x0 y0 with ⟨p⟩
          have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ S → b ∉ S →
              ∃ u ∈ S, ∃ w ∉ S, H.Adj u w := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact False.elim (hb ha)
            | @cons a c b hac q' ihq =>
              intro ha hb
              by_cases hc : c ∈ S
              · exact ihq hc hb
              · exact ⟨a, ha, c, hc, hac⟩
          exact hwalk p hx0 hy0
        rcases hcross with ⟨u, huS, w, hwS, huw⟩
        let S' := insert w S
        have hS'card : S'.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hwS, hScard]
        let E := cfilter (fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ H.Adj e.1 e.2) Finset.univ
        let E' := cfilter (fun e : V × V => e.1 ∈ S' ∧ e.2 ∈ S' ∧ H.Adj e.1 e.2) Finset.univ
        have hEsub : E ⊆ E' := by
          intro e he
          rcases (mem_cfilter.mp he).2 with ⟨h1, h2, h3⟩
          exact mem_cfilter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem h1,
            Finset.mem_insert_of_mem h2, h3⟩
        have h1_in : (u, w) ∈ E' := mem_cfilter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_of_mem huS, Finset.mem_insert_self w S, huw⟩
        have h2_in : (w, u) ∈ E' := mem_cfilter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_self w S, Finset.mem_insert_of_mem huS, huw.symm⟩
        have h1_not : (u, w) ∉ E := by
          intro h
          exact hwS (mem_cfilter.mp h).2.2.1
        have h2_not : (w, u) ∉ E := by
          intro h
          exact hwS (mem_cfilter.mp h).2.1
        have hne_pair : (u, w) ≠ (w, u) := by
          intro heq
          have : u = w := congrArg Prod.fst heq
          exact hwS (this ▸ huS)
        have hsub2 : insert (u, w) (insert (w, u) E) ⊆ E' := by
          intro e he
          simp only [Finset.mem_insert] at he
          rcases he with rfl | rfl | heE
          · exact h1_in
          · exact h2_in
          · exact hEsub heE
        have hcard2 : (insert (u, w) (insert (w, u) E)).card = E.card + 2 := by
          have h1_not2 : (u, w) ∉ insert (w, u) E := by simp [hne_pair, h1_not]
          rw [Finset.card_insert_of_notMem h1_not2, Finset.card_insert_of_notMem h2_not]
        have hle2 : E.card + 2 ≤ E'.card := by
          rw [← hcard2]
          exact Finset.card_le_card hsub2
        refine ⟨S', hS'card, ?_⟩
        dsimp only [E, E'] at hle2
        omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  rcases hstep (Fintype.card V) hpos (le_refl _) with ⟨S, hScard, hSedge⟩
  have hSeq : S = Finset.univ := Finset.eq_univ_of_card S hScard
  have hEeq : cfilter (fun e : V × V => e.1 ∈ S ∧ e.2 ∈ S ∧ H.Adj e.1 e.2) Finset.univ =
      cfilter (fun e : V × V => H.Adj e.1 e.2) Finset.univ := by
    ext e
    simp [mem_cfilter, hSeq]
  rw [hEeq] at hSedge
  exact hSedge

theorem two_mul_edgesInside {n : Nat} (G : SimpleGraph (Fin n)) :
    2 * edgesInsideC G = (DC G).sum (fun v => (cfilter (fun w => G.Adj v w) (DC G)).card) := by
  let D := DC G
  have hlt_eq : D.sum (fun v => (cfilter (fun w => w < v ∧ G.Adj v w) D).card) = edgesInsideC G := by
    let E1 := cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∈ D ∧ e.1 < e.2 ∧ G.Adj e.1 e.2) Finset.univ
    let E2 := cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∈ D ∧ e.2 < e.1 ∧ G.Adj e.1 e.2) Finset.univ
    have hE1 : E1.card = edgesInsideC G := by
      dsimp only [edgesInsideC, D]
      have hbi : E1 = (DC G).biUnion (fun v => (cfilter (fun w => v < w ∧ G.Adj v w) (DC G)).image (fun w => (v, w))) := by
        ext ⟨v, w⟩
        simp only [E1, D, mem_cfilter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hv, hw, hlt, hadj⟩
          exact ⟨v, hv, w, ⟨hw, hlt, hadj⟩, rfl⟩
        · rintro ⟨v', hv', w', ⟨hw', hlt, hadj⟩, heq⟩
          have h1 : v' = v := congrArg Prod.fst heq
          have h2 : w' = w := congrArg Prod.snd heq
          subst h1; subst h2
          exact ⟨hv', hw', hlt, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        exact Finset.card_image_of_injective _ (fun w1 w2 hw => congrArg Prod.snd hw)
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨w2, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    have hE2 : E2.card = D.sum (fun v => (cfilter (fun w => w < v ∧ G.Adj v w) D).card) := by
      have hbi : E2 = D.biUnion (fun v => (cfilter (fun w => w < v ∧ G.Adj v w) D).image (fun w => (v, w))) := by
        ext ⟨v, w⟩
        simp only [E2, mem_cfilter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hv, hw, hlt, hadj⟩
          exact ⟨v, hv, w, ⟨hw, hlt, hadj⟩, rfl⟩
        · rintro ⟨v', hv', w', ⟨hw', hlt, hadj⟩, heq⟩
          have h1 : v' = v := congrArg Prod.fst heq
          have h2 : w' = w := congrArg Prod.snd heq
          subst h1; subst h2
          exact ⟨hv', hw', hlt, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        exact Finset.card_image_of_injective _ (fun w1 w2 hw => congrArg Prod.snd hw)
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨w2, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    have hswap : E2 = E1.image Prod.swap := by
      ext ⟨v, w⟩
      simp only [E1, E2, mem_cfilter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hv, hw, hlt, hadj⟩
        exact ⟨(w, v), ⟨hw, hv, hlt, hadj.symm⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hlt, hadj⟩, heq⟩
        have h1 : b = v := congrArg Prod.fst heq
        have h2 : a = w := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hb, ha, hlt, hadj.symm⟩
    have hcard_eq : E2.card = E1.card := by
      rw [hswap]
      exact Finset.card_image_of_injective _ Prod.swap_injective
    omega
  have hsplit : ∀ v ∈ D, (cfilter (fun w => G.Adj v w) D).card =
      (cfilter (fun w => v < w ∧ G.Adj v w) D).card +
      (cfilter (fun w => w < v ∧ G.Adj v w) D).card := by
    intro v _
    have hunion : cfilter (fun w => G.Adj v w) D =
        cfilter (fun w => v < w ∧ G.Adj v w) D ∪ cfilter (fun w => w < v ∧ G.Adj v w) D := by
      ext w
      simp only [mem_cfilter, Finset.mem_union]
      constructor
      · rintro ⟨hwD, hadj⟩
        have hne : v ≠ w := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hwD, hlt, hadj⟩
        · exact Or.inr ⟨hwD, hgt, hadj⟩
      · rintro (⟨hwD, _, hadj⟩ | ⟨hwD, _, hadj⟩)
        · exact ⟨hwD, hadj⟩
        · exact ⟨hwD, hadj⟩
    have hdisj : Disjoint (cfilter (fun w => v < w ∧ G.Adj v w) D)
        (cfilter (fun w => w < v ∧ G.Adj v w) D) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hlt1 := (mem_cfilter.mp h1).2.1
      have hlt2 := (mem_cfilter.mp h2).2.1
      exact lt_asymm hlt1 hlt2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsum : D.sum (fun v => (cfilter (fun w => G.Adj v w) D).card) =
      D.sum (fun v => (cfilter (fun w => v < w ∧ G.Adj v w) D).card) +
      D.sum (fun v => (cfilter (fun w => w < v ∧ G.Adj v w) D).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  have hE_def : edgesInsideC G = D.sum (fun v => (cfilter (fun w => v < w ∧ G.Adj v w) D).card) := rfl
  dsimp only [D] at hlt_eq hsum hE_def
  omega

theorem deg_sum_split {n : Nat} (G : SimpleGraph (Fin n)) :
    (DC G).sum (fun v => degC G v - 1) + (DC G).card =
      2 * edgesInsideC G +
      (cfilter (fun e : Fin n × Fin n => e.1 ∈ DC G ∧ e.2 ∉ DC G ∧ G.Adj e.1 e.2) Finset.univ).card := by
  let D := DC G
  have hsub1 : D.sum (fun v => degC G v - 1) + D.card = D.sum (fun v => degC G v) := by
    have h1 : D.card = D.sum (fun _ => 1) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have h4 : 4 ≤ degC G v := (mem_cfilter.mp hv).2
    omega
  have hdeg_split : ∀ v : Fin n, degC G v =
      (cfilter (fun w => G.Adj v w) D).card +
      (cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ).card := by
    intro v
    have hunion : cfilter (fun w => G.Adj v w) Finset.univ =
        cfilter (fun w => G.Adj v w) D ∪ cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ := by
      ext w
      simp only [mem_cfilter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hw : w ∈ D <;> simp [hw]
    have hdisj : Disjoint (cfilter (fun w => G.Adj v w) D)
        (cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (mem_cfilter.mp h2).2.1 (mem_cfilter.mp h1).1
    dsimp only [degC]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcross : (cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∉ D ∧ G.Adj e.1 e.2) Finset.univ).card =
      D.sum (fun v => (cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ).card) := by
    have hbi : cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∉ D ∧ G.Adj e.1 e.2) Finset.univ =
        D.biUnion (fun v => (cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [mem_cfilter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hv, hw, hadj⟩
        exact ⟨v, hv, w, ⟨hw, hadj⟩, rfl⟩
      · rintro ⟨v', hv', w', ⟨hw', hadj⟩, heq⟩
        have h1 : v' = v := congrArg Prod.fst heq
        have h2 : w' = w := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      exact Finset.card_image_of_injective _ (fun w1 w2 hw => congrArg Prod.snd hw)
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  have hsum_deg : D.sum (fun v => degC G v) =
      D.sum (fun v => (cfilter (fun w => G.Adj v w) D).card) +
      D.sum (fun v => (cfilter (fun w => w ∉ D ∧ G.Adj v w) Finset.univ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => hdeg_split v)
  have h2e := two_mul_edgesInside G
  dsimp only [D] at hsub1 hsum_deg hcross
  omega

theorem comps_bound {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    let Comps := (Finset.univ \ DC G).image (compOf G)
    Comps.card + edgesInsideC G ≤ 1 + (DC G).sum (fun v => degC G v - 1) := by
  intro Comps
  let D := DC G
  let V := (↥Comps) ⊕ (↥D)
  let adjAux : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl C, Sum.inr v => ∃ u ∈ C.val, G.Adj u v.val
    | Sum.inr v, Sum.inl C => ∃ u ∈ C.val, G.Adj v.val u
    | Sum.inr v1, Sum.inr v2 => G.Adj v1.val v2.val
  let H : SimpleGraph V := {
    Adj := adjAux
    symm := ⟨by
      intro x y h
      cases x with
      | inl C1 =>
        cases y with
        | inl C2 => exact h
        | inr v => rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
      | inr v1 =>
        cases y with
        | inl C2 => rcases h with ⟨u, hu, hadj⟩; exact ⟨u, hu, hadj.symm⟩
        | inr v2 => exact h.symm⟩
    loopless := ⟨by
      intro x
      cases x with
      | inl C => exact id
      | inr v => exact G.loopless.irrefl v.val⟩
  }
  let proj : Fin n → V := fun v =>
    if hv : v ∈ D then Sum.inr ⟨v, hv⟩
    else Sum.inl ⟨compOf G v, Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
  have hproj_surj : Function.Surjective proj := by
    intro x
    cases x with
    | inl C =>
      rcases Finset.mem_image.mp C.property with ⟨u, hu, hCu⟩
      have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
      refine ⟨u, ?_⟩
      dsimp only [proj]
      rw [dif_neg huD]
      congr 1
      exact Subtype.ext hCu
    | inr v =>
      refine ⟨v.val, ?_⟩
      dsimp only [proj]
      rw [dif_pos v.property]
  have hproj_edge : ∀ x y : Fin n, G.Adj x y → proj x = proj y ∨ H.Adj (proj x) (proj y) := by
    intro x y hadj
    dsimp only [proj]
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · simp only [hx, hy, ↓reduceDIte]
      right
      exact hadj
    · simp only [hx, hy, ↓reduceDIte]
      right
      exact ⟨y, mem_compOf_self G hy, hadj⟩
    · simp only [hx, hy, ↓reduceDIte]
      right
      exact ⟨x, mem_compOf_self G hx, hadj⟩
    · simp only [hx, hy, ↓reduceDIte]
      left
      congr 1
      apply Subtype.ext
      exact (compOf_eq_iff G hx hy).mpr (SimpleGraph.Adj.reachable hadj)
  have hHconn : H.Connected := by
    haveI : Nonempty V := ⟨proj hconn.nonempty.some⟩
    refine ⟨by
      intro x y
      rcases hproj_surj x with ⟨u, rfl⟩
      rcases hproj_surj y with ⟨v, rfl⟩
      rcases hconn u v with ⟨p⟩
      have hwalk : ∀ {a b : Fin n} (q : G.Walk a b), H.Reachable (proj a) (proj b) := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c b hac q' ihq =>
          rcases hproj_edge a c hac with heq | hadj
          · rw [heq]; exact ihq
          · exact (SimpleGraph.Adj.reachable hadj).trans ihq
      exact hwalk p⟩
  have hlower := connected_dir_edges_lower H hHconn
  have hVcard : Fintype.card V = Comps.card + D.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  let Edir := cfilter (fun e : V × V => H.Adj e.1 e.2) Finset.univ
  let EDD := cfilter (fun e : V × V => H.Adj e.1 e.2 ∧ e.1.isRight ∧ e.2.isRight) Finset.univ
  let ECD := cfilter (fun e : V × V => H.Adj e.1 e.2 ∧ e.1.isLeft ∧ e.2.isRight) Finset.univ
  let EDC := cfilter (fun e : V × V => H.Adj e.1 e.2 ∧ e.1.isRight ∧ e.2.isLeft) Finset.univ
  have hEdir_sub : Edir ⊆ EDD ∪ ECD ∪ EDC := by
    intro ⟨x, y⟩ he
    have hadj : H.Adj x y := (mem_cfilter.mp he).2
    cases x with
    | inl C1 =>
      cases y with
      | inl C2 => exact False.elim hadj
      | inr v2 =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hadj, rfl, rfl⟩))
    | inr v1 =>
      cases y with
      | inl C2 =>
        exact Finset.mem_union_right _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hadj, rfl, rfl⟩)
      | inr v2 =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_cfilter.mpr ⟨Finset.mem_univ _, hadj, rfl, rfl⟩))
  have hEdir_le : Edir.card ≤ EDD.card + ECD.card + EDC.card := by
    calc Edir.card ≤ (EDD ∪ ECD ∪ EDC).card := Finset.card_le_card hEdir_sub
      _ ≤ (EDD ∪ ECD).card + EDC.card := Finset.card_union_le _ _
      _ ≤ EDD.card + ECD.card + EDC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  let E_in_G := cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∈ D ∧ G.Adj e.1 e.2) Finset.univ
  have hEDD_le : EDD.card ≤ E_in_G.card := by
    let f : V × V → Fin n × Fin n := fun e =>
      match e.1, e.2 with
      | Sum.inr v1, Sum.inr v2 => (v1.val, v2.val)
      | _, _ => (⟨0, hconn.nonempty.some.isLt |> fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩,
                 ⟨0, hconn.nonempty.some.isLt |> fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩)
    have hinj : Set.InjOn f EDD := by
      intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      have hp1 := (mem_cfilter.mp h1).2
      have hp2 := (mem_cfilter.mp h2).2
      cases x1 with
      | inl _ => simp at hp1
      | inr v1 =>
        cases y1 with
        | inl _ => simp at hp1
        | inr w1 =>
          cases x2 with
          | inl _ => simp at hp2
          | inr v2 =>
            cases y2 with
            | inl _ => simp at hp2
            | inr w2 =>
              dsimp only [f] at heq
              have hv : v1 = v2 := Subtype.ext (congrArg Prod.fst heq)
              have hw : w1 = w2 := Subtype.ext (congrArg Prod.snd heq)
              subst hv; subst hw; rfl
    have hsub : EDD.image f ⊆ E_in_G := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨x, y⟩, hxy, rfl⟩
      have hprop := (mem_cfilter.mp hxy).2
      cases x with
      | inl _ => simp at hprop
      | inr v1 =>
        cases y with
        | inl _ => simp at hprop
        | inr v2 =>
          exact mem_cfilter.mpr ⟨Finset.mem_univ _, v1.property, v2.property, hprop.1⟩
    calc EDD.card = (EDD.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ E_in_G.card := Finset.card_le_card hsub
  have hE_in_G_card : E_in_G.card = 2 * edgesInsideC G := by
    rw [two_mul_edgesInside G]
    have hbi : E_in_G = D.biUnion (fun v => (cfilter (fun w => G.Adj v w) D).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [E_in_G, mem_cfilter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hv, hw, hadj⟩
        exact ⟨v, hv, w, ⟨hw, hadj⟩, rfl⟩
      · rintro ⟨v', hv', w', ⟨hw', hadj⟩, heq⟩
        have h1 : v' = v := congrArg Prod.fst heq
        have h2 : w' = w := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      exact Finset.card_image_of_injective _ (fun w1 w2 hw => congrArg Prod.snd hw)
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  let E_cross := cfilter (fun e : Fin n × Fin n => e.1 ∈ D ∧ e.2 ∉ D ∧ G.Adj e.1 e.2) Finset.univ
  have hEDC_le : EDC.card ≤ E_cross.card := by
    let g : Fin n × Fin n → V × V := fun e => (proj e.1, proj e.2)
    have hsurj : EDC ⊆ E_cross.image g := by
      intro ⟨x, y⟩ hxy
      have hprop := (mem_cfilter.mp hxy).2
      cases x with
      | inl _ => simp at hprop
      | inr v =>
        cases y with
        | inr _ => simp at hprop
        | inl C =>
          rcases hprop.1 with ⟨u, huC, hadj⟩
          rcases Finset.mem_image.mp C.property with ⟨u0, hu0, hCu0⟩
          have hu_comp : compOf G u = C.val := by
            rw [← hCu0] at huC ⊢
            exact compOf_mem_eq G huC
          have huD : u ∉ D := by
            rw [← hCu0] at huC
            exact compOf_subset_compl G u0 u huC
          refine Finset.mem_image.mpr ⟨(v.val, u), mem_cfilter.mpr ⟨Finset.mem_univ _, v.property, huD, hadj⟩, ?_⟩
          dsimp only [g, proj]
          rw [dif_pos v.property, dif_neg huD]
          congr 2
          exact Subtype.ext hu_comp
    calc EDC.card ≤ (E_cross.image g).card := Finset.card_le_card hsurj
      _ ≤ E_cross.card := Finset.card_image_le
  have hECD_eq_EDC : ECD.card = EDC.card := by
    have hswap : ECD = EDC.image Prod.swap := by
      ext ⟨x, y⟩
      simp only [ECD, EDC, mem_cfilter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨(y, x), ⟨hadj.symm, hy, hx⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hadj, ha, hb⟩, heq⟩
        have h1 : b = x := congrArg Prod.fst heq
        have h2 : a = y := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hadj.symm, hb, ha⟩
    rw [hswap]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  have hsum := deg_sum_split G
  rw [hVcard] at hlower
  dsimp only [Edir, E_cross, D] at hlower hEdir_le hEDD_le hE_in_G_card hEDC_le hECD_eq_EDC
  have hpos_V : 1 ≤ Comps.card + (DC G).card := by
    have := Fintype.card_pos_iff.mpr hHconn.nonempty
    dsimp only [D] at hVcard
    omega
  omega

theorem list_color_connected_slack {n : Nat} (G : SimpleGraph (Fin n)) :
    ∀ (m : Nat) (S : Finset (Fin n)) (r : Fin n) (L : Fin n → Finset (Fin 3)),
      S.card = m →
      ∀ (hr : r ∈ S),
      (∀ u, ∀ hu : u ∈ S, (G.induce {v : Fin n | v ∈ S}).Reachable ⟨u, hu⟩ ⟨r, hr⟩) →
      (∀ u ∈ S, u ≠ r → (cfilter (fun w => G.Adj u w) S).card ≤ (L u).card) →
      (cfilter (fun w => G.Adj r w) S).card < (L r).card →
      ∃ c : Fin n → Fin 3,
        (∀ u ∈ S, c u ∈ L u) ∧
        (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) := by
  intro m
  induction m with
  | zero =>
    intro S r _ hcard hr
    have := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ m ih =>
    intro S r L hcard hr hreach hdeg hdegr
    by_cases hm0 : m = 0
    · subst hm0
      have hSeq : S = {r} := Finset.card_eq_one.mp hcard |> fun ⟨z, hz⟩ => by
        have hrz : r ∈ ({z} : Finset (Fin n)) := hz ▸ hr
        rw [Finset.mem_singleton] at hrz
        rw [hz, hrz]
      have hLr_pos : 0 < (L r).card := by omega
      rcases Finset.card_pos.mp hLr_pos with ⟨col, hcol⟩
      refine ⟨fun _ => col, ?_, ?_⟩
      · intro u hu
        rw [hSeq, Finset.mem_singleton] at hu
        rw [hu]
        exact hcol
      · intro u hu w hw hadj
        rw [hSeq, Finset.mem_singleton] at hu hw
        rw [hu, hw] at hadj
        exact False.elim (G.loopless.irrefl r hadj)
    · let GS := G.induce {v : Fin n | v ∈ S}
      let distToR : Fin n → Nat := fun u =>
        if hu : u ∈ S then
          sInf {len : Nat | ∃ p : GS.Walk ⟨u, hu⟩ ⟨r, hr⟩, p.length = len}
        else 0
      have hdist_spec : ∀ u (hu : u ∈ S),
          ∃ p : GS.Walk ⟨u, hu⟩ ⟨r, hr⟩, p.length = distToR u := by
        intro u hu
        have hne : {len : Nat | ∃ p : GS.Walk ⟨u, hu⟩ ⟨r, hr⟩, p.length = len}.Nonempty := by
          rcases hreach u hu with ⟨p⟩
          exact ⟨p.length, p, rfl⟩
        have hmem := Nat.sInf_mem hne
        dsimp only [distToR]
        rw [dif_pos hu]
        exact hmem
      have hdist_le : ∀ u (hu : u ∈ S) (p : GS.Walk ⟨u, hu⟩ ⟨r, hr⟩), distToR u ≤ p.length := by
        intro u hu p
        dsimp only [distToR]
        rw [dif_pos hu]
        exact Nat.sInf_le ⟨p, rfl⟩
      have hSne : S.Nonempty := ⟨r, hr⟩
      rcases Finset.exists_max_image S distToR hSne with ⟨u0, hu0S, hu0_max⟩
      have hu0_ne_r : u0 ≠ r := by
        have hlt1 : 1 < S.card := by omega
        have hex_other : ∃ v ∈ S, v ≠ r := by
          by_contra hall
          push Not at hall
          have hsub : S ⊆ {r} := fun v hv => Finset.mem_singleton.mpr (hall v hv)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle
          omega
        rcases hex_other with ⟨v, hvS, hvne⟩
        rcases hdist_spec v hvS with ⟨pv, hpv⟩
        have hv_pos : 1 ≤ distToR v := by
          rw [← hpv]
          cases pv with
          | nil => exact False.elim (hvne rfl)
          | cons _ _ => simp
        have hmax := hu0_max v hvS
        have hr_zero : distToR r = 0 := by
          have := hdist_le r hr SimpleGraph.Walk.nil
          simp at this
          exact this
        intro heq
        rw [heq, hr_zero] at hmax
        omega
      rcases hdist_spec u0 hu0S with ⟨pu0, hpu0⟩
      have hu0_deg_pos : 1 ≤ (cfilter (fun w => G.Adj u0 w) S).card := by
        cases pu0 with
        | nil => exact False.elim (hu0_ne_r rfl)
        | @cons _ w _ hadj _ =>
          exact Finset.card_pos.mpr ⟨w.val, mem_cfilter.mpr ⟨w.property, hadj⟩⟩
      have hLu0_pos : 0 < (L u0).card := by
        have := hdeg u0 hu0S hu0_ne_r
        omega
      rcases Finset.card_pos.mp hLu0_pos with ⟨col, hcol⟩
      let S' := S.erase u0
      have hS'card : S'.card = m := by
        rw [Finset.card_erase_of_mem hu0S, hcard]
        omega
      have hr' : r ∈ S' := Finset.mem_erase.mpr ⟨hu0_ne_r.symm, hr⟩
      have hreach' : ∀ u, ∀ hu' : u ∈ S',
          (G.induce {v : Fin n | v ∈ S'}).Reachable ⟨u, hu'⟩ ⟨r, hr'⟩ := by
        intro u hu'
        have huS : u ∈ S := Finset.mem_of_mem_erase hu'
        have hu_ne : u ≠ u0 := (Finset.mem_erase.mp hu').1
        rcases hdist_spec u huS with ⟨pu, hpu⟩
        have hno_u0 : (⟨u0, hu0S⟩ : {v : Fin n // v ∈ S}) ∉ pu.support := by
          intro hmem
          let pt := pu.takeUntil ⟨u0, hu0S⟩ hmem
          let pd := pu.dropUntil ⟨u0, hu0S⟩ hmem
          have hlen_add : pt.length + pd.length = pu.length := by
            have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec pu hmem)
            rw [SimpleGraph.Walk.length_append] at this
            exact this
          have hpt_pos : 1 ≤ pt.length := by
            by_contra hlt1
            have hlen0 : pt.length = 0 := by omega
            exact hu_ne (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hlen0))
          have hdu0_le : distToR u0 ≤ pd.length := hdist_le u0 hu0S pd
          have hmax := hu0_max u huS
          omega
        have hlift : ∀ {a b : {v : Fin n // v ∈ S}} (q : GS.Walk a b),
            (⟨u0, hu0S⟩ : {v : Fin n // v ∈ S}) ∉ q.support →
            ∀ (ha' : a.val ∈ S') (hb' : b.val ∈ S'),
              (G.induce {v : Fin n | v ∈ S'}).Reachable ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ := by
          intro a b q
          induction q with
          | nil =>
            intro _ ha' hb'
            exact SimpleGraph.Reachable.refl _
          | @cons a c b hac q' ihq =>
            intro hnot ha' hb'
            have hc_ne : c ≠ ⟨u0, hu0S⟩ := by
              intro hceq
              apply hnot
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem a (hceq ▸ SimpleGraph.Walk.start_mem_support q')
            have hc' : c.val ∈ S' := Finset.mem_erase.mpr ⟨fun heq => hc_ne (Subtype.ext heq), c.property⟩
            have hnot' : (⟨u0, hu0S⟩ : {v : Fin n // v ∈ S}) ∉ q'.support := by
              intro hm
              apply hnot
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem a hm
            exact (SimpleGraph.Adj.reachable (G := G.induce {v : Fin n | v ∈ S'})
              (u := ⟨a.val, ha'⟩) (v := ⟨c.val, hc'⟩) hac).trans (ihq hnot' hc' hb')
        exact hlift pu hno_u0 hu' hr'
      let L' : Fin n → Finset (Fin 3) := fun v =>
        @ite (Finset (Fin 3)) (G.Adj u0 v) (Classical.propDecidable _) ((L v).erase col) (L v)
      have hdeg_step : ∀ v ∈ S',
          (G.Adj u0 v → (cfilter (fun w => G.Adj v w) S').card + 1 = (cfilter (fun w => G.Adj v w) S).card) ∧
          (¬ G.Adj u0 v → cfilter (fun w => G.Adj v w) S' = cfilter (fun w => G.Adj v w) S) := by
        intro v _
        constructor
        · intro hadj
          have heq : cfilter (fun w => G.Adj v w) S' = (cfilter (fun w => G.Adj v w) S).erase u0 := by
            ext w
            simp only [S', mem_cfilter, Finset.mem_erase]
            tauto
          have hu0_in : u0 ∈ cfilter (fun w => G.Adj v w) S :=
            mem_cfilter.mpr ⟨hu0S, hadj.symm⟩
          rw [heq, Finset.card_erase_of_mem hu0_in]
          have hpos := Finset.card_pos.mpr ⟨u0, hu0_in⟩
          omega
        · intro hnadj
          ext w
          simp only [S', mem_cfilter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hwS⟩, hadj⟩; exact ⟨hwS, hadj⟩
          · rintro ⟨hwS, hadj⟩
            exact ⟨⟨fun heq => hnadj (heq ▸ hadj.symm), hwS⟩, hadj⟩
      have hL'_card : ∀ v : Fin n, G.Adj u0 v → (L v).card ≤ (L' v).card + 1 := by
        intro v hadj
        dsimp only [L']
        simp only [hadj, ↓reduceIte]
        by_cases hmem : col ∈ L v
        · rw [Finset.card_erase_of_mem hmem]
          have := Finset.card_pos.mpr ⟨col, hmem⟩
          omega
        · rw [Finset.erase_eq_of_notMem hmem]
          omega
      have hdeg' : ∀ u ∈ S', u ≠ r → (cfilter (fun w => G.Adj u w) S').card ≤ (L' u).card := by
        intro u hu' hune
        have huS : u ∈ S := Finset.mem_of_mem_erase hu'
        have h0 := hdeg u huS hune
        by_cases hadj : G.Adj u0 u
        · have h1 := (hdeg_step u hu').1 hadj
          have h2 := hL'_card u hadj
          omega
        · have h1 := (hdeg_step u hu').2 hadj
          rw [h1]
          dsimp only [L']
          simp only [hadj, ↓reduceIte]
          exact h0
      have hdegr' : (cfilter (fun w => G.Adj r w) S').card < (L' r).card := by
        by_cases hadj : G.Adj u0 r
        · have h1 := (hdeg_step r hr').1 hadj
          have h2 := hL'_card r hadj
          omega
        · have h1 := (hdeg_step r hr').2 hadj
          rw [h1]
          dsimp only [L']
          simp only [hadj, ↓reduceIte]
          exact hdegr
      rcases ih S' r L' hS'card hr' hreach' hdeg' hdegr' with ⟨c', hc'L, hc'adj⟩
      let c : Fin n → Fin 3 := fun v => if v = u0 then col else c' v
      refine ⟨c, ?_, ?_⟩
      · intro u huS
        dsimp only [c]
        by_cases hu : u = u0
        · simp only [hu, ↓reduceIte]; exact hcol
        · simp only [hu, ↓reduceIte]
          have hu' : u ∈ S' := Finset.mem_erase.mpr ⟨hu, huS⟩
          have hmem := hc'L u hu'
          dsimp only [L'] at hmem
          by_cases hadj : G.Adj u0 u
          · simp only [hadj, ↓reduceIte] at hmem
            exact Finset.mem_of_mem_erase hmem
          · simp only [hadj, ↓reduceIte] at hmem
            exact hmem
      · intro u huS w hwS hadj
        dsimp only [c]
        by_cases hu : u = u0
        · simp only [hu, ↓reduceIte]
          have hw : w ≠ u0 := fun heq => G.ne_of_adj hadj (hu.trans heq.symm)
          simp only [hw, ↓reduceIte]
          have hw' : w ∈ S' := Finset.mem_erase.mpr ⟨hw, hwS⟩
          have hmem := hc'L w hw'
          dsimp only [L'] at hmem
          have hadjw : G.Adj u0 w := hu ▸ hadj
          simp only [hadjw, ↓reduceIte] at hmem
          exact (Finset.mem_erase.mp hmem).1.symm
        · simp only [hu, ↓reduceIte]
          by_cases hw : w = u0
          · simp only [hw, ↓reduceIte]
            have hu' : u ∈ S' := Finset.mem_erase.mpr ⟨hu, huS⟩
            have hmem := hc'L u hu'
            dsimp only [L'] at hmem
            have hadju : G.Adj u0 u := hw ▸ hadj.symm
            simp only [hadju, ↓reduceIte] at hmem
            exact (Finset.mem_erase.mp hmem).1
          · simp only [hw, ↓reduceIte]
            exact hc'adj u (Finset.mem_erase.mpr ⟨hu, huS⟩) w (Finset.mem_erase.mpr ⟨hw, hwS⟩) hadj

def compValid {n k : Nat} (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
    (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3))
    (C : Finset (Fin n)) (boundary : (v : ↥(DC G)) → Fin 3) (x : Fin k → Bool) : Prop :=
  ∃ c : Fin n → Fin 3,
    (∀ u ∈ C, ∀ w ∈ C, G.Adj u w → c u ≠ c w) ∧
    (∀ u ∈ C, ∀ v : ↥(DC G), G.Adj u v.val → c u ≠ boundary v) ∧
    (∀ u ∈ C, ∀ a, fixed u = some a → c u = a) ∧
    (∀ i : Fin k, port i ∈ C → x i = false → c (port i) = refColor i)

theorem leaf_release_repairs {n k : Nat} (G : SimpleGraph (Fin n))
    (port : Fin k ↪ Fin n) (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3))
    (hport : ∀ i, degC G (port i) = 1 ∧ fixed (port i) = none)
    (hfixed : ∀ v a, fixed v = some a → degC G v = 1)
    (boundary : (v : ↥(DC G)) → Fin 3) (x : Fin k → Bool)
    (i0 : Fin k) (hx0 : x i0 = true) :
    compValid G port refColor fixed (compOf G (port i0)) boundary x := by
  let r := port i0
  have hrD : r ∉ DC G := deg_eq_one_not_mem_D G (hport i0).1
  let C := compOf G r
  have hrC : r ∈ C := mem_compOf_self G hrD
  let Pinned : Finset (Fin n) :=
    cfilter (fun u => (∃ a, fixed u = some a) ∨ (∃ i : Fin k, port i = u ∧ x i = false)) C
  let Free : Finset (Fin n) := C \ Pinned
  have hPin_deg : ∀ u ∈ Pinned, degC G u = 1 := by
    intro u hu
    rcases (mem_cfilter.mp hu).2 with ⟨a, ha⟩ | ⟨i, rfl, _⟩
    · exact hfixed u a ha
    · exact (hport i).1
  have hr_not_Pin : r ∉ Pinned := by
    intro hrP
    rcases (mem_cfilter.mp hrP).2 with ⟨a, ha⟩ | ⟨i, hi, hxi⟩
    · have := (hport i0).2
      rw [ha] at this
      cases this
    · have : i = i0 := port.injective hi
      subst this
      rw [hx0] at hxi
      cases hxi
  have hrFree : r ∈ Free := Finset.mem_sdiff.mpr ⟨hrC, hr_not_Pin⟩
  have hPin_indep : ∀ u ∈ Pinned, ∀ w ∈ Pinned, ¬ G.Adj u w := by
    intro u huP w hwP hadj
    have huC : u ∈ C := (mem_cfilter.mp huP).1
    have hcomp_eq : C = {u, w} := by
      have hcu : compOf G u = C := compOf_mem_eq G huC
      rw [← hcu]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases (mem_cfilter.mp hz).2 with ⟨huD, hzD, hreach⟩
        rcases hreach with ⟨p⟩
        have hstep : ∀ {a b : {v : Fin n // v ∉ DC G}} (q : (resGraph G).Walk a b),
            (a.val = u ∨ a.val = w) → (b.val = u ∨ b.val = w) := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a c b hac q' ihq =>
            intro ha
            apply ihq
            rcases ha with hau | haw
            · right
              have hac' : G.Adj u c.val := hau ▸ hac
              exact (deg_eq_one_unique_nbr G (hPin_deg u huP) hadj hac').symm
            · left
              have hac' : G.Adj w c.val := haw ▸ hac
              exact (deg_eq_one_unique_nbr G (hPin_deg w hwP) hadj.symm hac').symm
        exact hstep p (Or.inl rfl)
      · rintro (hz | hz)
        · rw [hz]
          exact mem_compOf_self G (compOf_subset_compl G r u huC)
        · rw [hz]
          exact compOf_adj_mem G (mem_compOf_self G (compOf_subset_compl G r u huC))
            (compOf_subset_compl G r w (mem_cfilter.mp hwP).1) hadj
    have hr_in : r ∈ ({u, w} : Finset (Fin n)) := hcomp_eq ▸ hrC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
    rcases hr_in with rfl | rfl
    · exact hr_not_Pin huP
    · exact hr_not_Pin hwP
  have hPin_no_D : ∀ u ∈ Pinned, ∀ v : ↥(DC G), ¬ G.Adj u v.val := by
    intro u huP v hadj
    have huC : u ∈ C := (mem_cfilter.mp huP).1
    have huD : u ∉ DC G := compOf_subset_compl G r u huC
    have hcomp_eq : C = {u} := by
      have hcu : compOf G u = C := compOf_mem_eq G huC
      rw [← hcu]
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        rcases (mem_cfilter.mp hz).2 with ⟨_, _, hreach⟩
        rcases hreach with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ c _ hac _ =>
          have hcv : c.val = v.val := deg_eq_one_unique_nbr G (hPin_deg u huP) hac hadj
          exact False.elim (c.property (hcv ▸ v.property))
      · rintro rfl
        exact mem_compOf_self G huD
    have hr_in : r ∈ ({u} : Finset (Fin n)) := hcomp_eq ▸ hrC
    rw [Finset.mem_singleton] at hr_in
    exact hr_not_Pin (hr_in ▸ huP)
  have hFree_conn : ∀ u, ∀ huFree : u ∈ Free,
      (G.induce {v : Fin n | v ∈ Free}).Reachable ⟨u, huFree⟩ ⟨r, hrFree⟩ := by
    intro u huFree
    have huC : u ∈ C := (Finset.mem_sdiff.mp huFree).1
    rcases (mem_cfilter.mp huC).2 with ⟨_, huD, hreach⟩
    rcases hreach.symm.exists_isPath with ⟨p, hpath⟩
    have hsupp_in_Free : ∀ z ∈ p.support, z.val ∈ Free := by
      intro z hz
      have hzC : z.val ∈ C := by
        have hcz : compOf G z.val = C := by
          have hz_reach : (resGraph G).Reachable ⟨r, hrD⟩ z :=
            (hreach.trans (SimpleGraph.Walk.reachable (p.takeUntil z hz))).symm.symm
          exact (compOf_eq_iff G z.property hrD).mpr hz_reach.symm
        rw [← hcz]
        exact mem_compOf_self G z.property
      refine Finset.mem_sdiff.mpr ⟨hzC, ?_⟩
      intro hzPin
      by_cases hzu : z = ⟨u, huD⟩
      · have h1 : z.val = u := congrArg Subtype.val hzu
        rw [h1] at hzPin
        exact (Finset.mem_sdiff.mp huFree).2 hzPin
      · by_cases hzr : z = ⟨r, hrD⟩
        · have h1 : z.val = r := congrArg Subtype.val hzr
          rw [h1] at hzPin
          exact hr_not_Pin hzPin
        · let pt := p.takeUntil z hz
          let pd := p.dropUntil z hz
          have hpt_ne : pt.length ≠ 0 := by
            intro h0
            exact hzu (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
          have hpd_ne : pd.length ≠ 0 := by
            intro h0
            exact hzr (SimpleGraph.Walk.eq_of_length_eq_zero h0)
          have hex1 : ∃ w1 : {v : Fin n // v ∉ DC G}, w1 ∈ pt.support ∧ w1 ≠ z ∧ G.Adj z.val w1.val := by
            cases hrev : pt.reverse with
            | nil =>
              have hlen0 : pt.length = 0 := by
                have := congrArg SimpleGraph.Walk.length hrev
                simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
                exact this
              exact False.elim (hpt_ne hlen0)
            | @cons _ w1 _ hadj _ =>
              refine ⟨w1, ?_, G.ne_of_adj hadj |> fun hne => fun heq => hne (congrArg Subtype.val heq).symm, hadj⟩
              have hw1 : w1 ∈ pt.reverse.support := by
                rw [hrev, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem z (SimpleGraph.Walk.start_mem_support _)
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
              exact hw1
          have hex2 : ∃ w2 : {v : Fin n // v ∉ DC G}, w2 ∈ pd.support ∧ w2 ≠ z ∧ G.Adj z.val w2.val := by
            cases hpd : pd with
            | nil =>
              have : pd.length = 0 := by simp [hpd]
              exact False.elim (hpd_ne this)
            | @cons _ w2 _ hadj _ =>
              refine ⟨w2, ?_, G.ne_of_adj hadj |> fun hne => fun heq => hne (congrArg Subtype.val heq).symm, hadj⟩
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem z (SimpleGraph.Walk.start_mem_support _)
          rcases hex1 with ⟨w1, hw1_pt, hw1_ne, hadj1⟩
          rcases hex2 with ⟨w2, hw2_pd, hw2_ne, hadj2⟩
          have hw12 : w1 = w2 := Subtype.ext (deg_eq_one_unique_nbr G (hPin_deg z.val hzPin) hadj1 hadj2)
          subst hw12
          have hnodup : p.support.Nodup := hpath.support_nodup
          have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p hz)
          rw [SimpleGraph.Walk.support_append] at hspec
          rw [← hspec] at hnodup
          have hw1_tail : w1 ∈ pd.support.tail := by
            cases hpd2 : pd with
            | nil =>
              rw [hpd2] at hw2_pd
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw2_pd
              exact False.elim (hw1_ne hw2_pd)
            | cons _ _ =>
              rw [hpd2, SimpleGraph.Walk.support_cons] at hw2_pd
              rw [SimpleGraph.Walk.support_cons, List.tail_cons]
              rcases List.mem_cons.mp hw2_pd with rfl | htl
              · exact False.elim (hw1_ne rfl)
              · exact htl
          have hdisj := List.nodup_append.mp hnodup
          exact hdisj.2.2 w1 hw1_pt w1 hw1_tail rfl
    have hlift : ∀ {a b : {v : Fin n // v ∉ DC G}} (q : (resGraph G).Walk a b),
        (∀ z ∈ q.support, z.val ∈ Free) →
        ∀ (haF : a.val ∈ Free) (hbF : b.val ∈ Free),
          (G.induce {v : Fin n | v ∈ Free}).Reachable ⟨a.val, haF⟩ ⟨b.val, hbF⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac q' ihq =>
        intro hall haF hbF
        have hcF : c.val ∈ Free := hall c (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support q'))
        have hall' : ∀ z ∈ q'.support, z.val ∈ Free := fun z hz => hall z (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem a hz)
        exact (SimpleGraph.Adj.reachable (G := G.induce {v : Fin n | v ∈ Free})
          (u := ⟨a.val, haF⟩) (v := ⟨c.val, hcF⟩) hac).trans (ihq hall' hcF hbF)
    exact hlift p hsupp_in_Free huFree hrFree
  let pinColor : Fin n → Fin 3 := fun u =>
    match fixed u with
    | some a => a
    | none =>
      @dite (Fin 3) (∃ i : Fin k, port i = u) (Classical.propDecidable _)
        (fun h => refColor (Classical.choose h)) (fun _ => 0)
  have hpinColor_fixed : ∀ u a, fixed u = some a → pinColor u = a := by
    intro u a ha
    dsimp only [pinColor]
    rw [ha]
  have hpinColor_port : ∀ i : Fin k, pinColor (port i) = refColor i := by
    intro i
    dsimp only [pinColor]
    rw [(hport i).2]
    have hex : ∃ j : Fin k, port j = port i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : port (Classical.choose hex) = port i := Classical.choose_spec hex
    rw [port.injective hch]
  let extColor : Fin n → Fin 3 := fun w =>
    if hD : w ∈ DC G then boundary ⟨w, hD⟩ else pinColor w
  let extNbrs : Fin n → Finset (Fin n) := fun u =>
    cfilter (fun w => G.Adj u w) (DC G ∪ Pinned)
  let Forb : Fin n → Finset (Fin 3) := fun u => (extNbrs u).image extColor
  let L : Fin n → Finset (Fin 3) := fun u => Finset.univ \ Forb u
  have hdeg_part : ∀ u ∈ Free,
      (extNbrs u).card + (cfilter (fun w => G.Adj u w) Free).card = degC G u := by
    intro u huFree
    have huC : u ∈ C := (Finset.mem_sdiff.mp huFree).1
    have hdisj : Disjoint (extNbrs u) (cfilter (fun w => G.Adj u w) Free) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hw1 := (mem_cfilter.mp h1).1
      have hw2 := (mem_cfilter.mp h2).1
      rw [Finset.mem_union] at hw1
      rw [Finset.mem_sdiff] at hw2
      rcases hw1 with hwD | hwP
      · exact compOf_subset_compl G r w hw2.1 hwD
      · exact hw2.2 hwP
    have hunion : extNbrs u ∪ cfilter (fun w => G.Adj u w) Free =
        cfilter (fun w => G.Adj u w) Finset.univ := by
      ext w
      simp only [extNbrs, Finset.mem_union, mem_cfilter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
      · intro hadj
        by_cases hwD : w ∈ DC G
        · exact Or.inl ⟨Or.inl hwD, hadj⟩
        · have hwC : w ∈ C := compOf_adj_mem G huC hwD hadj
          by_cases hwP : w ∈ Pinned
          · exact Or.inl ⟨Or.inr hwP, hadj⟩
          · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwC, hwP⟩, hadj⟩
    dsimp only [degC]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hL_card : ∀ u : Fin n, 3 - (extNbrs u).card ≤ (L u).card := by
    intro u
    have h1 : (Forb u).card ≤ (extNbrs u).card := Finset.card_image_le
    have h2 : (L u).card = 3 - (Forb u).card := by
      dsimp only [L]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg_Free : ∀ u ∈ Free, u ≠ r → (cfilter (fun w => G.Adj u w) Free).card ≤ (L u).card := by
    intro u huFree _
    have huD : u ∉ DC G := compOf_subset_compl G r u (Finset.mem_sdiff.mp huFree).1
    have hle3 := deg_lt_four_of_not_mem_D G huD
    have hpart := hdeg_part u huFree
    have hLc := hL_card u
    omega
  have hdeg_r : (cfilter (fun w => G.Adj r w) Free).card < (L r).card := by
    have hdeg1 : degC G r = 1 := (hport i0).1
    have hpart := hdeg_part r hrFree
    have hLc := hL_card r
    omega
  rcases list_color_connected_slack G Free.card Free r L rfl hrFree hFree_conn hdeg_Free hdeg_r with
    ⟨cF, hcFL, hcFadj⟩
  let c : Fin n → Fin 3 := fun u => if u ∈ Pinned then pinColor u else cF u
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro u huC w hwC hadj
    dsimp only [c]
    by_cases huP : u ∈ Pinned <;> by_cases hwP : w ∈ Pinned
    · exact False.elim (hPin_indep u huP w hwP hadj)
    · rw [if_pos huP, if_neg hwP]
      have hwF : w ∈ Free := Finset.mem_sdiff.mpr ⟨hwC, hwP⟩
      have hmem := hcFL w hwF
      dsimp only [L] at hmem
      have hnot := (Finset.mem_sdiff.mp hmem).2
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨u, mem_cfilter.mpr ⟨Finset.mem_union_right _ huP, hadj.symm⟩, ?_⟩
      dsimp only [extColor]
      rw [dif_neg (compOf_subset_compl G r u huC)]
      exact heq
    · rw [if_neg huP, if_pos hwP]
      have huF : u ∈ Free := Finset.mem_sdiff.mpr ⟨huC, huP⟩
      have hmem := hcFL u huF
      dsimp only [L] at hmem
      have hnot := (Finset.mem_sdiff.mp hmem).2
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨w, mem_cfilter.mpr ⟨Finset.mem_union_right _ hwP, hadj⟩, ?_⟩
      dsimp only [extColor]
      rw [dif_neg (compOf_subset_compl G r w hwC)]
      exact heq.symm
    · rw [if_neg huP, if_neg hwP]
      exact hcFadj u (Finset.mem_sdiff.mpr ⟨huC, huP⟩) w (Finset.mem_sdiff.mpr ⟨hwC, hwP⟩) hadj
  · intro u huC v hadj
    dsimp only [c]
    by_cases huP : u ∈ Pinned
    · exact False.elim (hPin_no_D u huP v hadj)
    · rw [if_neg huP]
      have huF : u ∈ Free := Finset.mem_sdiff.mpr ⟨huC, huP⟩
      have hmem := hcFL u huF
      dsimp only [L] at hmem
      have hnot := (Finset.mem_sdiff.mp hmem).2
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨v.val, mem_cfilter.mpr ⟨Finset.mem_union_left _ v.property, hadj⟩, ?_⟩
      dsimp only [extColor]
      rw [dif_pos v.property]
      exact heq.symm
  · intro u huC a ha
    have huP : u ∈ Pinned := mem_cfilter.mpr ⟨huC, Or.inl ⟨a, ha⟩⟩
    dsimp only [c]
    rw [if_pos huP]
    exact hpinColor_fixed u a ha
  · intro i hiC hxi
    have hiP : port i ∈ Pinned := mem_cfilter.mpr ⟨hiC, Or.inr ⟨i, rfl, hxi⟩⟩
    dsimp only [c]
    rw [if_pos hiP]
    exact hpinColor_port i

theorem main_core (n k : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
    (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3))
    (hconn : G.Connected)
    (hport : ∀ i, degC G (port i) = 1 ∧ fixed (port i) = none)
    (hfixed : ∀ v a, fixed v = some a → degC G v = 1) :
    ∃ (q : Nat) (group : Fin k → Fin q), Function.Surjective group ∧
      (∀ i j, group i = group j ↔
        ∃ (hi : port i ∉ DC G) (hj : port j ∉ DC G),
          (G.induce {v : Fin n | v ∉ DC G}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩) ∧
      q + fixedTouchC G fixed + edgesInsideC G ≤ 1 + (DC G).sum (fun v => degC G v - 1) ∧
      ∀ boundary : (v : ↥(DC G)) → Fin 3, ∃ need : Option (Finset (Fin q)),
        ∀ x : Fin k → Bool,
          (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
            (∀ v a, fixed v = some a → c v = a) ∧
            (∀ v : ↥(DC G), c v.val = boundary v) ∧
            ∀ i, x i = false → c (port i) = refColor i) ↔
          ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true := by
  let D := DC G
  let Comps := (Finset.univ \ D).image (compOf G)
  let Qsets : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin k => compOf G (port i))
  let q := Qsets.card
  let eQ : Qsets ≃ Fin q := Qsets.equivFin
  let group : Fin k → Fin q := fun i =>
    eQ ⟨compOf G (port i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hport_not_D : ∀ i : Fin k, port i ∉ D := fun i => deg_eq_one_not_mem_D G (hport i).1
  have hQ_sub : Qsets ⊆ Comps := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨port i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hport_not_D i⟩, rfl⟩
  have hsurj : Function.Surjective group := by
    intro b
    have hmem := (eQ.symm b).property
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    dsimp only [group]
    have hsub : (⟨compOf G (port i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : Qsets) = eQ.symm b :=
      Subtype.ext hi
    rw [hsub]
    exact eQ.apply_symm_apply b
  have hgroup_eq : ∀ i j : Fin k, group i = group j ↔
      ∃ (hi : port i ∉ D) (hj : port j ∉ D),
        (G.induce {v : Fin n | v ∉ D}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩ := by
    intro i j
    constructor
    · intro h
      have hsub : (⟨compOf G (port i), _⟩ : Qsets) = ⟨compOf G (port j), _⟩ := eQ.injective h
      have hceq : compOf G (port i) = compOf G (port j) := congrArg Subtype.val hsub
      exact ⟨hport_not_D i, hport_not_D j, (compOf_eq_iff G (hport_not_D i) (hport_not_D j)).mp hceq⟩
    · rintro ⟨hi, hj, hreach⟩
      have hceq : compOf G (port i) = compOf G (port j) := (compOf_eq_iff G hi hj).mpr hreach
      dsimp only [group]
      congr 1
      exact Subtype.ext hceq
  have hcount : q + fixedTouchC G fixed + edgesInsideC G ≤ 1 + D.sum (fun v => degC G v - 1) := by
    let Fset := fixedTouchSet G fixed
    let Fcomps := Fset.image (fun w => ({w} : Finset (Fin n)))
    have hF_comp_eq : ∀ w ∈ Fset, compOf G w = {w} := by
      intro w hw
      rcases (mem_cfilter.mp hw).2 with ⟨hsome, v, hvD, hadj⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
      have hdeg1 := hfixed w a ha
      have hwD : w ∉ D := deg_eq_one_not_mem_D G hdeg1
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        rcases (mem_cfilter.mp hz).2 with ⟨_, _, hreach⟩
        rcases hreach with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ c _ hac _ =>
          have hcv : c.val = v := deg_eq_one_unique_nbr G hdeg1 hac hadj
          exact False.elim (c.property (hcv ▸ hvD))
      · rintro rfl
        exact mem_compOf_self G hwD
    have hF_sub : Fcomps ⊆ Comps := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨w, hw, rfl⟩
      rcases (mem_cfilter.mp hw).2 with ⟨hsome, _, _, _⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
      have hwD : w ∉ D := deg_eq_one_not_mem_D G (hfixed w a ha)
      refine Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwD⟩, hF_comp_eq w hw⟩
    have hF_card : Fcomps.card = fixedTouchC G fixed := by
      dsimp only [Fcomps, fixedTouchC, Fset]
      exact Finset.card_image_of_injective _ (fun w1 w2 hw => Finset.singleton_injective hw)
    have hdisj : Disjoint Qsets Fcomps := by
      rw [Finset.disjoint_left]
      intro C hCQ hCF
      rcases Finset.mem_image.mp hCQ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hCF with ⟨w, hwF, hw_eq⟩
      have hpi_in : port i ∈ ({w} : Finset (Fin n)) := hw_eq ▸ mem_compOf_self G (hport_not_D i)
      rw [Finset.mem_singleton] at hpi_in
      have hsome := (mem_cfilter.mp hwF).2.1
      rw [← hpi_in, (hport i).2] at hsome
      simp at hsome
    have hqF_le : q + fixedTouchC G fixed ≤ Comps.card := by
      calc q + fixedTouchC G fixed = Qsets.card + Fcomps.card := by rw [hF_card]
        _ = (Qsets ∪ Fcomps).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Comps.card := Finset.card_le_card (Finset.union_subset hQ_sub hF_sub)
    have hcb := comps_bound G hconn
    dsimp only at hcb
    dsimp only [Comps, D] at hqF_le ⊢
    omega
  refine ⟨q, group, hsurj, hgroup_eq, hcount, ?_⟩
  intro boundary
  let Dok : Prop := ∀ u v : ↥D, G.Adj u.val v.val → boundary u ≠ boundary v
  let FixedOk : Prop := ∀ C ∈ Comps, C ∉ Qsets → compValid G port refColor fixed C boundary (fun _ => false)
  let okGlobal : Prop := Dok ∧ FixedOk
  let B : Finset (Fin q) :=
    cfilter (fun b : Fin q => ¬ compValid G port refColor fixed (eQ.symm b).val boundary (fun _ => false)) Finset.univ
  let need : Option (Finset (Fin q)) :=
    @dite (Option (Finset (Fin q))) okGlobal (Classical.propDecidable _) (fun _ => some B) (fun _ => none)
  refine ⟨need, ?_⟩
  intro x
  have hcomp_no_port : ∀ C ∈ Comps, C ∉ Qsets → ∀ i : Fin k, port i ∉ C := by
    intro C hC hnotQ i hiC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hceq : compOf G (port i) = compOf G u := compOf_mem_eq G hiC
    apply hnotQ
    rw [← hceq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hport_in_Qb : ∀ (b : Fin q) (i : Fin k), port i ∈ (eQ.symm b).val ↔ group i = b := by
    intro b i
    constructor
    · intro hi
      rcases Finset.mem_image.mp (eQ.symm b).property with ⟨j, _, hj⟩
      have hceq : compOf G (port i) = (eQ.symm b).val := by
        rw [← hj] at hi ⊢
        exact compOf_mem_eq G hi
      dsimp only [group]
      have hsub : (⟨compOf G (port i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : Qsets) = eQ.symm b :=
        Subtype.ext hceq
      rw [hsub]
      exact eQ.apply_symm_apply b
    · intro hg
      have hsub : (⟨compOf G (port i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : Qsets) = eQ.symm b := by
        have := congrArg eQ.symm hg
        dsimp only [group] at this
        rw [eQ.symm_apply_apply] at this
        exact this
      have hceq : compOf G (port i) = (eQ.symm b).val := congrArg Subtype.val hsub
      rw [← hceq]
      exact mem_compOf_self G (hport_not_D i)
  by_cases hok : okGlobal
  · have hneed_eq : need = some B := by
      dsimp only [need]
      simp only [hok, ↓reduceDIte]
    rw [hneed_eq]
    constructor
    · rintro ⟨c, hc_adj, hc_fix, hc_D, hc_port⟩
      refine ⟨B, rfl, ?_⟩
      intro b hbB
      have hnot_all_false : ¬ compValid G port refColor fixed (eQ.symm b).val boundary (fun _ => false) :=
        (mem_cfilter.mp hbB).2
      by_contra hnone
      push Not at hnone
      apply hnot_all_false
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro u _ w _ hadj; exact hc_adj u w hadj
      · intro u _ v hadj; rw [← hc_D v]; exact hc_adj u v.val hadj
      · intro u _ a ha; exact hc_fix u a ha
      · intro i hiC _
        have hgb : group i = b := (hport_in_Qb b i).mp hiC
        have hxf : x i = false := by
          cases hx : x i
          · rfl
          · exact False.elim (hnone i hgb hx)
        exact hc_port i hxf
    · rintro ⟨B', hBeq, hrel⟩
      have hB' : B' = B := Option.some.inj hBeq.symm
      subst hB'
      have hall_comp : ∀ C ∈ Comps, compValid G port refColor fixed C boundary x := by
        intro C hC
        by_cases hCQ : C ∈ Qsets
        · let b : Fin q := eQ ⟨C, hCQ⟩
          have hCb : (eQ.symm b).val = C := congrArg Subtype.val (eQ.symm_apply_apply ⟨C, hCQ⟩)
          by_cases hbB : b ∈ B
          · rcases hrel b hbB with ⟨i0, hgi0, hxi0⟩
            have hi0C : port i0 ∈ C := hCb ▸ (hport_in_Qb b i0).mpr hgi0
            have hCeq : compOf G (port i0) = C := by
              rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
              exact compOf_mem_eq G hi0C
            rw [← hCeq]
            exact leaf_release_repairs G port refColor fixed hport hfixed boundary x i0 hxi0
          · have hval0 : compValid G port refColor fixed C boundary (fun _ => false) := by
              by_contra hno
              apply hbB
              refine mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hCb]
              exact hno
            rcases hval0 with ⟨cC, h1, h2, h3, h4⟩
            exact ⟨cC, h1, h2, h3, fun i hiC _ => h4 i hiC rfl⟩
        · rcases hok.2 C hC hCQ with ⟨cC, h1, h2, h3, _⟩
          exact ⟨cC, h1, h2, h3, fun i hiC _ => False.elim (hcomp_no_port C hC hCQ i hiC)⟩
      let pickC : (C : Finset (Fin n)) → Fin n → Fin 3 := fun C =>
        @dite (Fin n → Fin 3) (compValid G port refColor fixed C boundary x) (Classical.propDecidable _)
          (fun h => Classical.choose h) (fun _ => fun _ => 0)
      have hpick_spec : ∀ C ∈ Comps,
          (∀ u ∈ C, ∀ w ∈ C, G.Adj u w → pickC C u ≠ pickC C w) ∧
          (∀ u ∈ C, ∀ v : ↥D, G.Adj u v.val → pickC C u ≠ boundary v) ∧
          (∀ u ∈ C, ∀ a, fixed u = some a → pickC C u = a) ∧
          (∀ i : Fin k, port i ∈ C → x i = false → pickC C (port i) = refColor i) := by
        intro C hC
        have hvalid := hall_comp C hC
        dsimp only [pickC]
        simp only [hvalid, ↓reduceDIte]
        exact Classical.choose_spec hvalid
      let c : Fin n → Fin 3 := fun v =>
        if hv : v ∈ D then boundary ⟨v, hv⟩ else pickC (compOf G v) v
      have hcomp_in : ∀ {v : Fin n}, v ∉ D → compOf G v ∈ Comps := fun {v} hv =>
        Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro u w hadj
        dsimp only [c]
        by_cases hu : u ∈ D <;> by_cases hw : w ∈ D
        · simp only [hu, hw, ↓reduceDIte]
          exact hok.1 ⟨u, hu⟩ ⟨w, hw⟩ hadj
        · simp only [hu, hw, ↓reduceDIte]
          have hsp := (hpick_spec (compOf G w) (hcomp_in hw)).2.1 w (mem_compOf_self G hw) ⟨u, hu⟩ hadj.symm
          exact hsp.symm
        · simp only [hu, hw, ↓reduceDIte]
          exact (hpick_spec (compOf G u) (hcomp_in hu)).2.1 u (mem_compOf_self G hu) ⟨w, hw⟩ hadj
        · simp only [hu, hw, ↓reduceDIte]
          have hceq : compOf G u = compOf G w := (compOf_eq_iff G hu hw).mpr (SimpleGraph.Adj.reachable hadj)
          rw [← hceq]
          have hw_in : w ∈ compOf G u := hceq ▸ mem_compOf_self G hw
          exact (hpick_spec (compOf G u) (hcomp_in hu)).1 u (mem_compOf_self G hu) w hw_in hadj
      · intro v a ha
        have hvD : v ∉ D := deg_eq_one_not_mem_D G (hfixed v a ha)
        dsimp only [c]
        rw [dif_neg hvD]
        exact (hpick_spec (compOf G v) (hcomp_in hvD)).2.2.1 v (mem_compOf_self G hvD) a ha
      · intro v
        dsimp only [c]
        rw [dif_pos v.property]
      · intro i hxi
        have hiD : port i ∉ D := hport_not_D i
        dsimp only [c]
        rw [dif_neg hiD]
        exact (hpick_spec (compOf G (port i)) (hcomp_in hiD)).2.2.2 i (mem_compOf_self G hiD) hxi
  · have hneed_eq : need = none := by
      dsimp only [need]
      simp only [hok, ↓reduceDIte]
    rw [hneed_eq]
    constructor
    · rintro ⟨c, hc_adj, hc_fix, hc_D, _⟩
      apply False.elim
      apply hok
      refine ⟨?_, ?_⟩
      · intro u v hadj
        rw [← hc_D u, ← hc_D v]
        exact hc_adj u.val v.val hadj
      · intro C hC hnotQ
        refine ⟨c, ?_, ?_, ?_, ?_⟩
        · intro u _ w _ hadj; exact hc_adj u w hadj
        · intro u _ v hadj; rw [← hc_D v]; exact hc_adj u v.val hadj
        · intro u _ a ha; exact hc_fix u a ha
        · intro i hiC _; exact False.elim (hcomp_no_port C hC hnotQ i hiC)
    · rintro ⟨B', hnone, _⟩
      cases hnone

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n k : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
      (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
      let vertices : Finset (Fin n) := Finset.univ
      let deg := fun v => (vertices.filter (fun w => G.Adj v w)).card
      let D := vertices.filter (fun v => 4 ≤ deg v)
      let edgesInside := D.sum (fun v => (D.filter (fun w => v < w ∧ G.Adj v w)).card)
      let fixedTouch := (vertices.filter
        (fun w => (fixed w).isSome = true ∧ ∃ v ∈ D, G.Adj w v)).card
      G.Connected →
      (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) →
      (∀ v a, fixed v = some a → deg v = 1) →
      ∃ (q : Nat) (group : Fin k → Fin q), Function.Surjective group ∧
        (∀ i j, group i = group j ↔
          ∃ (hi : port i ∉ D) (hj : port j ∉ D),
            (G.induce {v : Fin n | v ∉ D}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩) ∧
        q + fixedTouch + edgesInside ≤ 1 + D.sum (fun v => deg v - 1) ∧
        ∀ boundary : (v : ↥D) → Fin 3, ∃ need : Option (Finset (Fin q)),
          ∀ x : Fin k → Bool,
            (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
              (∀ v a, fixed v = some a → c v = a) ∧
              (∀ v : ↥D, c v.val = boundary v) ∧
              ∀ i, x i = false → c (port i) = refColor i) ↔
            ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true := by
  dsimp only
  intro n k G port refColor fixed hconn hport hfixed
  have hport' : ∀ i, degC G (port i) = 1 ∧ fixed (port i) = none := by
    intro i
    have hi := hport i
    unfold degC cfilter
    convert hi using 4
  have hfixed' : ∀ v a, fixed v = some a → degC G v = 1 := by
    intro v a ha
    have hv := hfixed v a ha
    unfold degC cfilter
    convert hv using 4
  have h := main_core n k G port refColor fixed hconn hport' hfixed'
  unfold edgesInsideC fixedTouchC fixedTouchSet at h
  unfold DC at h
  unfold degC at h
  unfold cfilter at h
  convert h using 40

end PEqualNP.Outside.L_pcx_500_aux

theorem PEqualNP.Outside.L_pcx_500 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat) (G : SimpleGraph (Fin n)) (port : Fin k ↪ Fin n)
  (refColor : Fin k → Fin 3) (fixed : Fin n → Option (Fin 3)),
  let vertices : Finset (Fin n) := Finset.univ
  let deg := fun v => (vertices.filter (fun w => G.Adj v w)).card
  let D := vertices.filter (fun v => 4 ≤ deg v)
  let edgesInside := D.sum (fun v => (D.filter (fun w => v < w ∧ G.Adj v w)).card)
  let fixedTouch := (vertices.filter
    (fun w => (fixed w).isSome = true ∧ ∃ v ∈ D, G.Adj w v)).card
  G.Connected →
  (∀ i, deg (port i) = 1 ∧ fixed (port i) = none) →
  (∀ v a, fixed v = some a → deg v = 1) →
  ∃ (q : Nat) (group : Fin k → Fin q), Function.Surjective group ∧
    (∀ i j, group i = group j ↔
      ∃ (hi : port i ∉ D) (hj : port j ∉ D),
        (G.induce {v : Fin n | v ∉ D}).Reachable ⟨port i, hi⟩ ⟨port j, hj⟩) ∧
    q + fixedTouch + edgesInside ≤ 1 + D.sum (fun v => deg v - 1) ∧
    ∀ boundary : (v : ↥D) → Fin 3, ∃ need : Option (Finset (Fin q)),
      ∀ x : Fin k → Bool,
        (∃ c : Fin n → Fin 3, (∀ v w, G.Adj v w → c v ≠ c w) ∧
          (∀ v a, fixed v = some a → c v = a) ∧
          (∀ v : ↥D, c v.val = boundary v) ∧
          ∀ i, x i = false → c (port i) = refColor i) ↔
        ∃ B, need = some B ∧ ∀ b ∈ B, ∃ i, group i = b ∧ x i = true := by
  exact PEqualNP.Outside.L_pcx_500_aux.main

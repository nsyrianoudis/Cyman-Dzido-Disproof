/-
  Lemma A: in an MRH graph on ≥ 7 vertices no vertex has three neighbours of degree 3.
  Combined with `mrh_edges_of_lemmaA` this gives |E| ≥ 5n/3 for every MRH graph with n ≥ 7.
-/
import CymanDzido.Basic

open SimpleGraph Finset Classical

set_option linter.unusedSectionVars false

namespace CymanDzido

variable {V : Type*} [Fintype V]

section Helpers
variable {H : SimpleGraph V} {a : V} {p : H.Walk a a}

lemma zn_two (hp : p.IsHamiltonianCycle) (v : V) : (p.toSubgraph.neighborSet v).ncard = 2 :=
  hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)

/-- An `H`-vertex with exactly two `H`-neighbours has both edges on the Hamiltonian cycle. -/
lemma forced_adj (hp : p.IsHamiltonianCycle) {u x : V} (hu : (H.neighborSet u).ncard = 2)
    (hx : H.Adj u x) : p.toSubgraph.Adj u x := by
  have heq : p.toSubgraph.neighborSet u = H.neighborSet u :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u)
      (by rw [hu, zn_two hp u]) (Set.toFinite _)
  have : x ∈ p.toSubgraph.neighborSet u := by rw [heq]; exact hx
  exact this

/-- If two distinct cycle-neighbours of `v` are known, they are all of them. -/
lemma zn_pair (hp : p.IsHamiltonianCycle) {v x y : V} (hx : p.toSubgraph.Adj v x)
    (hy : p.toSubgraph.Adj v y) (hxy : x ≠ y) : ∀ z, p.toSubgraph.Adj v z → z = x ∨ z = y := by
  have hsub : ({x, y} : Set V) ⊆ p.toSubgraph.neighborSet v := by
    intro z hz
    rcases hz with rfl | hz
    · exact hx
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hy
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [zn_two hp v, Set.ncard_pair hxy])
    (Set.toFinite _)
  intro z hz
  have : z ∈ ({x, y} : Set V) := by rw [heq]; exact hz
  simpa using this

/-- A Hamiltonian cycle has no proper nonempty vertex set closed under cycle adjacency. -/
lemma no_closed_set (hp : p.IsHamiltonianCycle) (W : Finset V) {x : V} (hx : x ∈ W)
    (hcard : W.card < Fintype.card V) (hW : ∀ u ∈ W, ∀ v, p.toSubgraph.Adj u v → v ∈ W) :
    False := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ W := by
    by_contra h; push Not at h
    have : (univ : Finset V) ⊆ W := fun z _ => h z
    have := card_le_card this; rw [card_univ] at this; omega
  have key : ∀ {s t : V} (q : H.Walk s t), s ∈ W → t ∉ W → (∀ e ∈ q.edges, e ∈ p.edges) → False := by
    intro s t q hs ht hq
    obtain ⟨d, hd, hd1, hd2⟩ := q.exists_boundary_dart (W : Set V) hs ht
    have he : s(d.fst, d.snd) ∈ p.edges := hq _ (by
      have : d.edge ∈ q.edges := List.mem_map_of_mem hd
      simpa [Dart.edge] using this)
    exact hd2 (hW _ hd1 _ (Walk.adj_toSubgraph_iff_mem_edges.mpr he))
  by_cases ha : a ∈ W
  · exact key (p.takeUntil y (hp.mem_support y)) ha hy
      (fun e he => p.edges_takeUntil_subset_edges _ he)
  · refine key (p.takeUntil x (hp.mem_support x)).reverse hx ha ?_
    intro e he
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact p.edges_takeUntil_subset_edges _ he

end Helpers

section MatchingHelpers
variable {G : SimpleGraph V}

lemma nbr_delete_of_mem {s : Set (Sym2 V)} (hs : IsEdgeMatching G s) {u z : V} (hz : s(u, z) ∈ s) :
    (G.deleteEdges s).neighborSet u = G.neighborSet u \ {z} := by
  ext x
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro rfl; exact h2 hz
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun hx => h2 ?_⟩
    have := hs.2 _ hx _ hz u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.mp this

lemma nbr_delete_untouched {s : Set (Sym2 V)} {u : V} (hu : ∀ e ∈ s, u ∉ e) :
    (G.deleteEdges s).neighborSet u = G.neighborSet u := by
  ext x
  simp only [mem_neighborSet, deleteEdges_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, fun hx => hu _ hx (Sym2.mem_mk_left _ _)⟩⟩

lemma ncard_nbr (u : V) : (G.neighborSet u).ncard = G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

lemma ncard_nbr_sdiff {u z : V} (hd : G.degree u = 3) (hz : G.Adj u z) :
    (G.neighborSet u \ {z}).ncard = 2 := by
  rw [Set.ncard_sdiff_singleton_of_mem (show z ∈ G.neighborSet u from hz), ncard_nbr, hd]

/-- Neighbour data of a degree-3 vertex `u` adjacent to `w`. -/
lemma nbrs3 {u w : V} (hd : G.degree u = 3) (hw : G.Adj u w) :
    ∃ x y, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ G.Adj u x ∧ G.Adj u y ∧ ∀ z, G.Adj u z → z = w ∨ z = x ∨ z = y := by
  have hc : ((G.neighborFinset u).erase w).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset u w).mpr hw), card_neighborFinset_eq_degree, hd]
  obtain ⟨x, y, hxy, hxyeq⟩ := card_eq_two.mp hc
  have hx : x ∈ (G.neighborFinset u).erase w := by rw [hxyeq]; simp
  have hy : y ∈ (G.neighborFinset u).erase w := by rw [hxyeq]; simp
  rw [mem_erase, mem_neighborFinset] at hx hy
  refine ⟨x, y, hxy, hx.1, hy.1, hx.2, hy.2, fun z hz => ?_⟩
  by_cases hzw : z = w
  · exact Or.inl hzw
  · have : z ∈ (G.neighborFinset u).erase w := by rw [mem_erase, mem_neighborFinset]; exact ⟨hzw, hz⟩
    rw [hxyeq] at this; simp at this; tauto

lemma matching1 {a b : V} (hab : G.Adj a b) : IsEdgeMatching G {s(a, b)} := by
  refine ⟨?_, ?_⟩
  · intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact hab
  · intro e he f hf _ _ _; rw [Set.mem_singleton_iff] at he hf; rw [he, hf]

lemma matching2 {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) : IsEdgeMatching G {s(a, b), s(c, d)} := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases he with rfl | he
    · exact hab
    · rw [Set.mem_singleton_iff] at he; subst he; exact hcd
  · intro e he f hf v hve hvf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> try rfl
    all_goals (rw [Sym2.mem_iff] at hve hvf; rcases hve with rfl | rfl <;> rcases hvf with h | h <;>
      first | exact absurd h ‹_› | exact absurd h.symm ‹_›)

lemma matching3 {a b c d e f : V} (hab : G.Adj a b) (hcd : G.Adj c d) (hef : G.Adj e f)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d)
    (h5 : a ≠ e) (h6 : a ≠ f) (h7 : b ≠ e) (h8 : b ≠ f)
    (h9 : c ≠ e) (h10 : c ≠ f) (h11 : d ≠ e) (h12 : d ≠ f) :
    IsEdgeMatching G {s(a, b), s(c, d), s(e, f)} := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hab
    · exact hcd
    · exact hef
  · intro x hx y hy v hvx hvy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> try rfl
    all_goals (rw [Sym2.mem_iff] at hvx hvy; rcases hvx with rfl | rfl <;> rcases hvy with h | h <;>
      first | exact absurd h ‹_› | exact absurd h.symm ‹_›)

end MatchingHelpers

section Main
variable {G : SimpleGraph V}

lemma three_forced_false {H : SimpleGraph V} (hH : H.IsHamiltonian) (hn : 3 ≤ Fintype.card V)
    {w u1 u2 u3 : V} (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (a1 : H.Adj w u1) (a2 : H.Adj w u2) (a3 : H.Adj w u3)
    (d1 : (H.neighborSet u1).ncard = 2) (d2 : (H.neighborSet u2).ncard = 2)
    (d3 : (H.neighborSet u3).ncard = 2) : False := by
  have := forced_neighbours_le_two hH hn w {u1, u2, u3} (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨a1, d1⟩
    · exact ⟨a2, d2⟩
    · exact ⟨a3, d3⟩)
  rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at this
  omega

/-- A degree-3 vertex with three known distinct neighbours has no others. -/
lemma nbrs_of_three {u a b c : V} (hd : G.degree u = 3) (ha : G.Adj u a) (hb : G.Adj u b)
    (hc : G.Adj u c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ v, G.Adj u v → v = a ∨ v = b ∨ v = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have hcard : (G.neighborFinset u).card ≤ ({a, b, c} : Finset V).card := by
    rw [card_neighborFinset_eq_degree, hd, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq := eq_of_subset_of_card_le hsub hcard
  intro v hv
  have : v ∈ ({a, b, c} : Finset V) := by rw [heq]; simpa
  simpa using this

lemma zadj_to_adj {s : Set (Sym2 V)} {a : V} {p : (G.deleteEdges s).Walk a a} {x y : V}
    (h : p.toSubgraph.Adj x y) : G.Adj x y :=
  ((deleteEdges_adj ..).mp (p.toSubgraph.adj_sub h)).1

lemma lemmaA_case1 (hG : MRH G) (hn : 7 ≤ Fintype.card V) {w u1 u2 u3 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (aw1 : G.Adj w u1) (aw2 : G.Adj w u2) (aw3 : G.Adj w u3)
    (d1 : G.degree u1 = 3) (d2 : G.degree u2 = 3) (d3 : G.degree u3 = 3)
    (a12 : G.Adj u1 u2) : False := by
  have hw1 := G.ne_of_adj aw1; have hw2 := G.ne_of_adj aw2; have hw3 := G.ne_of_adj aw3
  by_cases hz : ∃ z, G.Adj u3 z ∧ z ≠ w ∧ z ≠ u1 ∧ z ≠ u2
  · obtain ⟨z, a3z, hzw, hz1, hz2⟩ := hz
    have hz3 : u3 ≠ z := G.ne_of_adj a3z
    have hm := matching2 a12 a3z h13 (Ne.symm hz1) h23 (Ne.symm hz2)
    have hH := hG _ hm
    have e1 := nbr_delete_of_mem hm (u := u1) (z := u2) (by simp)
    have e2 := nbr_delete_of_mem hm (u := u2) (z := u1) (by simp [Sym2.eq_swap])
    have e3 := nbr_delete_of_mem hm (u := u3) (z := z) (by simp)
    refine three_forced_false (w := w) hH (by omega) h12 h13 h23 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [deleteEdges_adj]; refine ⟨aw1, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [deleteEdges_adj]; refine ⟨aw2, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [deleteEdges_adj]; refine ⟨aw3, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [e1]; exact ncard_nbr_sdiff d1 a12
    · rw [e2]; exact ncard_nbr_sdiff d2 a12.symm
    · rw [e3]; exact ncard_nbr_sdiff d3 a3z
  · push Not at hz
    obtain ⟨x, y, hxy, hxw, hyw, a3x, a3y, -⟩ := nbrs3 d3 aw3.symm
    have hx := hz x a3x hxw; have hy := hz y a3y hyw
    have a31 : G.Adj u3 u1 := by
      by_cases hx1 : x = u1
      · rw [← hx1]; exact a3x
      · by_cases hy1 : y = u1
        · rw [← hy1]; exact a3y
        · exact absurd ((hx hx1).trans (hy hy1).symm) hxy
    have a32 : G.Adj u3 u2 := by
      by_cases hx2 : x = u2
      · rw [← hx2]; exact a3x
      · by_cases hy2 : y = u2
        · rw [← hy2]; exact a3y
        · have h1 : x = u1 := by by_contra h; exact hx2 (hx h)
          have h2 : y = u1 := by by_contra h; exact hy2 (hy h)
          exact absurd (h1.trans h2.symm) hxy
    have N2 := nbrs_of_three d2 aw2.symm a12.symm a32.symm hw1 hw3 h13
    have N3 := nbrs_of_three d3 aw3.symm a31 a32 hw1 hw2 h12
    have hm := matching1 aw1
    have hH := hG _ hm
    obtain ⟨b, p, hp⟩ := hH (by omega)
    have e1 := nbr_delete_of_mem hm (u := u1) (z := w) (by simp [Sym2.eq_swap])
    have d1' : ((G.deleteEdges {s(w, u1)}).neighborSet u1).ncard = 2 := by
      rw [e1]; exact ncard_nbr_sdiff d1 aw1.symm
    have hA : ∀ {x y : V}, G.Adj x y → x ≠ w → y ≠ w → (G.deleteEdges {s(w, u1)}).Adj x y := by
      intro x y hxy hx hy
      rw [deleteEdges_adj]; refine ⟨hxy, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    have z12 := forced_adj hp d1' (hA a12 hw1.symm hw2.symm)
    have z13 := forced_adj hp d1' (hA a31.symm hw1.symm hw3.symm)
    have Z1 := zn_pair hp z12 z13 h23
    by_cases z23 : p.toSubgraph.Adj u2 u3
    · have Z2 := zn_pair hp z12.symm z23 h13
      have Z3 := zn_pair hp z13.symm z23.symm h12
      refine no_closed_set hp {u1, u2, u3} (x := u1) (by simp) ?_ ?_
      · exact (card_le_three).trans_lt (by omega)
      · intro u hu v hv
        simp only [mem_insert, mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl
        · rcases Z1 v hv with h | h <;> simp [h]
        · rcases Z2 v hv with h | h <;> simp [h]
        · rcases Z3 v hv with h | h <;> simp [h]
    · obtain ⟨c2, hc2, hc21⟩ := Set.exists_ne_of_one_lt_ncard (by rw [zn_two hp u2]; omega) u1
      have hc2' : p.toSubgraph.Adj u2 c2 := hc2
      have c2w : c2 = w := by
        rcases N2 c2 (zadj_to_adj hc2') with h | h | h
        · exact h
        · exact absurd h hc21
        · subst h; exact absurd hc2' z23
      obtain ⟨c3, hc3, hc31⟩ := Set.exists_ne_of_one_lt_ncard (by rw [zn_two hp u3]; omega) u1
      have hc3' : p.toSubgraph.Adj u3 c3 := hc3
      have c3w : c3 = w := by
        rcases N3 c3 (zadj_to_adj hc3') with h | h | h
        · exact h
        · exact absurd h hc31
        · subst h; exact absurd hc3'.symm z23
      rw [c2w] at hc2'; rw [c3w] at hc3'
      have Zw := zn_pair hp hc2'.symm hc3'.symm h23
      have Z2 := zn_pair hp z12.symm hc2' hw1.symm
      have Z3 := zn_pair hp z13.symm hc3' hw1.symm
      refine no_closed_set hp ([w, u1, u2, u3].toFinset) (x := u1) (by simp) ?_ ?_
      · exact (List.toFinset_card_le _).trans_lt (by simp; omega)
      · intro u hu v hv
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl
        · rcases Zw v hv with h | h <;> simp [h]
        · rcases Z1 v hv with h | h <;> simp [h]
        · rcases Z2 v hv with h | h <;> simp [h]
        · rcases Z3 v hv with h | h <;> simp [h]

lemma sym2_ne {x y a b : V} (h : ¬ (x = a ∧ y = b)) (h' : ¬ (x = b ∧ y = a)) : s(x, y) ≠ s(a, b) := by
  intro e; rcases Sym2.eq_iff.mp e with h1 | h1
  · exact h h1
  · exact h' h1

set_option maxHeartbeats 2000000 in
lemma lemmaA_case2 (hG : MRH G) (hn : 7 ≤ Fintype.card V) {w u1 u2 u3 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (aw1 : G.Adj w u1) (aw2 : G.Adj w u2) (aw3 : G.Adj w u3)
    (d1 : G.degree u1 = 3) (d2 : G.degree u2 = 3) (d3 : G.degree u3 = 3)
    (n12 : ¬ G.Adj u1 u2) (n13 : ¬ G.Adj u1 u3) (n23 : ¬ G.Adj u2 u3) : False := by
  have hw1 := G.ne_of_adj aw1; have hw2 := G.ne_of_adj aw2; have hw3 := G.ne_of_adj aw3
  -- Case 2a: a system of distinct representatives
  have sdr : ∀ z1 z2 z3, G.Adj u1 z1 → z1 ≠ w → G.Adj u2 z2 → z2 ≠ w → G.Adj u3 z3 → z3 ≠ w →
      z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 → False := by
    intro z1 z2 z3 a1 b1 a2 b2 a3 b3 c12 c13 c23
    have i1 := G.ne_of_adj a1; have i2 := G.ne_of_adj a2; have i3 := G.ne_of_adj a3
    have x12 : u1 ≠ z2 := by rintro rfl; exact n12 a2.symm
    have x13 : u1 ≠ z3 := by rintro rfl; exact n13 a3.symm
    have x21 : u2 ≠ z1 := by rintro rfl; exact n12 a1
    have x23 : u2 ≠ z3 := by rintro rfl; exact n23 a3.symm
    have x31 : u3 ≠ z1 := by rintro rfl; exact n13 a1
    have x32 : u3 ≠ z2 := by rintro rfl; exact n23 a2
    have hm := matching3 a1 a2 a3 h12 x12 (Ne.symm x21) c12 h13 x13 (Ne.symm x31) c13 h23 x23
      (Ne.symm x32) c23
    have hH := hG _ hm
    have e1 := nbr_delete_of_mem hm (u := u1) (z := z1) (by simp)
    have e2 := nbr_delete_of_mem hm (u := u2) (z := z2) (by simp)
    have e3 := nbr_delete_of_mem hm (u := u3) (z := z3) (by simp)
    refine three_forced_false (w := w) hH (by omega) h12 h13 h23 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [deleteEdges_adj]; refine ⟨aw1, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [deleteEdges_adj]; refine ⟨aw2, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [deleteEdges_adj]; refine ⟨aw3, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; tauto
    · rw [e1]; exact ncard_nbr_sdiff d1 a1
    · rw [e2]; exact ncard_nbr_sdiff d2 a2
    · rw [e3]; exact ncard_nbr_sdiff d3 a3
  -- Case 2b: all three have the same two further neighbours p, q
  obtain ⟨pp, qq, hpq, hpw, hqw, a1p, a1q, N1⟩ := nbrs3 d1 aw1.symm
  obtain ⟨x2, y2, hxy2, hx2w, hy2w, a2x, a2y, -⟩ := nbrs3 d2 aw2.symm
  obtain ⟨x3, y3, hxy3, hx3w, hy3w, a3x, a3y, -⟩ := nbrs3 d3 aw3.symm
  -- choose from {pp, qq} an element different from a given t
  have pick : ∀ t : V, ∃ z, (z = pp ∨ z = qq) ∧ z ≠ t := by
    intro t; by_cases h : pp = t
    · exact ⟨qq, Or.inr rfl, fun h' => hpq (h.trans h'.symm)⟩
    · exact ⟨pp, Or.inl rfl, h⟩
  have only2 : ∀ y, G.Adj u2 y → y ≠ w → y = pp ∨ y = qq := by
    intro y hy hyw; by_contra hc; push Not at hc
    obtain ⟨z3, a3z, hz3w, hz3y⟩ : ∃ z3, G.Adj u3 z3 ∧ z3 ≠ w ∧ z3 ≠ y := by
      by_cases h : x3 = y
      · exact ⟨y3, a3y, hy3w, fun h' => hxy3 (h.trans h'.symm)⟩
      · exact ⟨x3, a3x, hx3w, h⟩
    obtain ⟨z1, hz1, hz13⟩ := pick z3
    have a1z : G.Adj u1 z1 := by rcases hz1 with rfl | rfl <;> assumption
    have hz1w : z1 ≠ w := by rcases hz1 with rfl | rfl <;> assumption
    have hz1y : z1 ≠ y := by rcases hz1 with rfl | rfl <;> [exact fun h => hc.1 h.symm; exact fun h => hc.2 h.symm]
    exact sdr z1 y z3 a1z hz1w hy hyw a3z hz3w hz1y hz13 (Ne.symm hz3y)
  have only3 : ∀ y, G.Adj u3 y → y ≠ w → y = pp ∨ y = qq := by
    intro y hy hyw; by_contra hc; push Not at hc
    obtain ⟨z2, a2z, hz2w, hz2y⟩ : ∃ z2, G.Adj u2 z2 ∧ z2 ≠ w ∧ z2 ≠ y := by
      by_cases h : x2 = y
      · exact ⟨y2, a2y, hy2w, fun h' => hxy2 (h.trans h'.symm)⟩
      · exact ⟨x2, a2x, hx2w, h⟩
    obtain ⟨z1, hz1, hz12⟩ := pick z2
    have a1z : G.Adj u1 z1 := by rcases hz1 with rfl | rfl <;> assumption
    have hz1w : z1 ≠ w := by rcases hz1 with rfl | rfl <;> assumption
    have hz1y : z1 ≠ y := by rcases hz1 with rfl | rfl <;> [exact fun h => hc.1 h.symm; exact fun h => hc.2 h.symm]
    exact sdr z1 z2 y a1z hz1w a2z hz2w hy hyw hz12 hz1y hz2y
  have both : ∀ u x y, G.Adj u x → G.Adj u y → x ≠ y → (x = pp ∨ x = qq) → (y = pp ∨ y = qq) →
      G.Adj u pp ∧ G.Adj u qq := by
    intro u x y ax ay hxy hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨ax, ay⟩
    · exact ⟨ay, ax⟩
    · exact absurd rfl hxy
  obtain ⟨a2p, a2q⟩ := both u2 x2 y2 a2x a2y hxy2 (only2 x2 a2x hx2w) (only2 y2 a2y hy2w)
  obtain ⟨a3p, a3q⟩ := both u3 x3 y3 a3x a3y hxy3 (only3 x3 a3x hx3w) (only3 y3 a3y hy3w)
  have N3 := nbrs_of_three d3 aw3.symm a3p a3q (Ne.symm hpw) (Ne.symm hqw) hpq
  have i1p := G.ne_of_adj a1p; have i1q := G.ne_of_adj a1q
  have i2p := G.ne_of_adj a2p; have i2q := G.ne_of_adj a2q
  have i3p := G.ne_of_adj a3p; have i3q := G.ne_of_adj a3q
  have hm := matching2 a1p a2q h12 i1q (Ne.symm i2p) hpq
  have hH := hG _ hm
  obtain ⟨b, p, hp⟩ := hH (by omega)
  have e1 := nbr_delete_of_mem hm (u := u1) (z := pp) (by simp)
  have e2 := nbr_delete_of_mem hm (u := u2) (z := qq) (by simp)
  have e3 := nbr_delete_untouched (G := G) (s := {s(u1, pp), s(u2, qq)}) (u := u3) (by
    intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> rw [Sym2.mem_iff] <;> rintro (h | h)
    · exact h13 h.symm
    · exact i3p h
    · exact h23 h.symm
    · exact i3q h)
  have d1' : ((G.deleteEdges {s(u1, pp), s(u2, qq)}).neighborSet u1).ncard = 2 := by
    rw [e1]; exact ncard_nbr_sdiff d1 a1p
  have d2' : ((G.deleteEdges {s(u1, pp), s(u2, qq)}).neighborSet u2).ncard = 2 := by
    rw [e2]; exact ncard_nbr_sdiff d2 a2q
  have hA : ∀ {x y : V}, G.Adj x y → s(x, y) ≠ s(u1, pp) → s(x, y) ≠ s(u2, qq) →
      (G.deleteEdges {s(u1, pp), s(u2, qq)}).Adj x y := by
    intro x y hxy h1 h2
    rw [deleteEdges_adj]; refine ⟨hxy, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have z1w := forced_adj hp d1' (hA aw1.symm (sym2_ne (fun h => hpw h.2.symm) (fun h => i1p h.1)) (sym2_ne (fun h => h12 h.1) (fun h => i1q h.1)))
  have z1q := forced_adj hp d1' (hA a1q (sym2_ne (fun h => hpq h.2.symm) (fun h => i1p h.1)) (sym2_ne (fun h => h12 h.1) (fun h => i1q h.1)))
  have z2w := forced_adj hp d2' (hA aw2.symm (sym2_ne (fun h => h12 h.1.symm) (fun h => i2p h.1)) (sym2_ne (fun h => hqw h.2.symm) (fun h => i2q h.1)))
  have z2p := forced_adj hp d2' (hA a2p (sym2_ne (fun h => h12 h.1.symm) (fun h => i2p h.1)) (sym2_ne (fun h => hpq h.2) (fun h => i2q h.1)))
  have Zw := zn_pair hp z1w.symm z2w.symm h12
  have Z1 := zn_pair hp z1w z1q (Ne.symm hqw)
  have Z2 := zn_pair hp z2w z2p (Ne.symm hpw)
  -- u3's cycle neighbours are exactly pp and qq
  have hsub : p.toSubgraph.neighborSet u3 ⊆ {pp, qq} := by
    intro v hv
    have hv' : p.toSubgraph.Adj u3 v := hv
    rcases N3 v (zadj_to_adj hv') with h | h | h
    · subst h
      rcases Zw u3 hv'.symm with h' | h'
      · exact absurd h' (Ne.symm h13)
      · exact absurd h' (Ne.symm h23)
    · simp [h]
    · simp [h]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [zn_two hp u3, Set.ncard_pair hpq])
    (Set.toFinite _)
  have z3p : p.toSubgraph.Adj u3 pp := by
    have : pp ∈ p.toSubgraph.neighborSet u3 := by rw [heq]; simp
    exact this
  have z3q : p.toSubgraph.Adj u3 qq := by
    have : qq ∈ p.toSubgraph.neighborSet u3 := by rw [heq]; simp
    exact this
  have Z3 := zn_pair hp z3p z3q hpq
  have Zp := zn_pair hp z2p.symm z3p.symm h23
  have Zq := zn_pair hp z1q.symm z3q.symm h13
  refine no_closed_set hp ([w, u1, u2, u3, pp, qq].toFinset) (x := u1) (by simp) ?_ ?_
  · exact (List.toFinset_card_le _).trans_lt (by simp; omega)
  · intro u hu v hv
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases Zw v hv with h | h <;> simp [h]
    · rcases Z1 v hv with h | h <;> simp [h]
    · rcases Z2 v hv with h | h <;> simp [h]
    · rcases Z3 v hv with h | h <;> simp [h]
    · rcases Zp v hv with h | h <;> simp [h]
    · rcases Zq v hv with h | h <;> simp [h]

/-- **Lemma A.** In an MRH graph on ≥ 7 vertices, no vertex has three neighbours of degree 3.
(The hypothesis n ≥ 7 is needed: K4 and K_{3,3} are MRH and violate the conclusion.) -/
theorem lemmaA (hG : MRH G) (hn : 7 ≤ Fintype.card V) (w : V) :
    ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card ≤ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := two_lt_card.mp hlt
  simp only [mem_filter, mem_neighborFinset] at hu1 hu2 hu3
  obtain ⟨aw1, d1⟩ := hu1; obtain ⟨aw2, d2⟩ := hu2; obtain ⟨aw3, d3⟩ := hu3
  by_cases c12 : G.Adj u1 u2
  · exact lemmaA_case1 hG hn h12 h13 h23 aw1 aw2 aw3 d1 d2 d3 c12
  by_cases c13 : G.Adj u1 u3
  · exact lemmaA_case1 hG hn h13 h12 (Ne.symm h23) aw1 aw3 aw2 d1 d3 d2 c13
  by_cases c23 : G.Adj u2 u3
  · exact lemmaA_case1 hG hn h23 (Ne.symm h12) (Ne.symm h13) aw2 aw3 aw1 d2 d3 d1 c23
  exact lemmaA_case2 hG hn h12 h13 h23 aw1 aw2 aw3 d1 d2 d3 c12 c13 c23

/-- **Corollary A′.** Every MRH graph on n ≥ 7 vertices has at least 5n/3 edges (6|E| ≥ 10n). -/
theorem mrh_five_thirds (hG : MRH G) (hn : 7 ≤ Fintype.card V) :
    10 * Fintype.card V ≤ 6 * G.edgeFinset.card :=
  mrh_edges_of_lemmaA hG (by omega) (lemmaA hG hn)

end Main

end CymanDzido

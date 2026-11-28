/-
  Cyman–Dzido conjecture, formalization of the lower-bound side.
  F → (P3, C_n) on n ≥ 4 vertices  ⇔  F − M is Hamiltonian for every matching M of F.
  We formalize the right-hand side as `MRH` ("matching-robust Hamiltonian").
  The equivalence with the Ramsey arrow (red P3-free ⇔ red graph is a matching; blue C_n on
  n vertices ⇔ Hamiltonian cycle) is formalized as `CymanDzido.arrowsP3Cn_iff_mrh` in
  CymanDzidoDisproof/Robust.lean. Not formalized: |V(F)| = r(P3, C_n) = n (paper Theorem 2, FLPS 1974).
-/
import Mathlib

open SimpleGraph Finset Classical

namespace CymanDzido

variable {V : Type*} [Fintype V]

/-- `s` is (the edge set of) a matching of `G`: a set of edges of `G`, no two sharing a vertex. -/
def IsEdgeMatching (G : SimpleGraph V) (s : Set (Sym2 V)) : Prop :=
  s ⊆ G.edgeSet ∧ ∀ e ∈ s, ∀ f ∈ s, ∀ v : V, v ∈ e → v ∈ f → e = f

/-- Matching-robust Hamiltonian: `G − M` is Hamiltonian for every matching `M` of `G`. -/
def MRH (G : SimpleGraph V) : Prop :=
  ∀ s : Set (Sym2 V), IsEdgeMatching G s → (G.deleteEdges s).IsHamiltonian

/-- MRH is monotone under adding edges (SPEC §4). -/
theorem mrh_mono {G G' : SimpleGraph V} (h : G ≤ G') (hG : MRH G) : MRH G' := by
  intro s' ⟨_, hdisj⟩
  have hm : IsEdgeMatching G (s' ∩ G.edgeSet) :=
    ⟨Set.inter_subset_right, fun e he f hf v hv hv' => hdisj e he.1 f hf.1 v hv hv'⟩
  refine (hG _ hm).mono ?_
  intro a b hab
  rw [deleteEdges_adj] at hab ⊢
  refine ⟨h hab.1, fun hs => hab.2 ⟨hs, G.mem_edgeSet.mpr hab.1⟩⟩

/-- Every vertex of a Hamiltonian graph on ≥ 3 vertices has ≥ 2 neighbours. -/
theorem two_le_ncard_of_isHamiltonian {H : SimpleGraph V} (hH : H.IsHamiltonian)
    (hcard : 3 ≤ Fintype.card V) (v : V) : 2 ≤ (H.neighborSet v).ncard := by
  obtain ⟨a, p, hp⟩ := hH (by omega)
  have h2 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset v) (Set.toFinite _)
  omega

/-- Lemma F (forcing): in a Hamiltonian graph `H` on ≥ 3 vertices, a vertex `w` has at most two
neighbours of `H`-degree exactly 2 (each such neighbour forces its edge to `w` into every Hamiltonian
cycle, and a Hamiltonian cycle uses exactly two edges at `w`). This is the engine of Lemma A. -/
theorem forced_neighbours_le_two {H : SimpleGraph V} (hH : H.IsHamiltonian)
    (hcard : 3 ≤ Fintype.card V) (w : V) (T : Finset V)
    (hT : ∀ u ∈ T, H.Adj w u ∧ (H.neighborSet u).ncard = 2) : T.card ≤ 2 := by
  obtain ⟨a, p, hp⟩ := hH (by omega)
  have hw2 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
  have hsub : (T : Set V) ⊆ p.toSubgraph.neighborSet w := by
    intro u hu
    obtain ⟨hadj, hu2⟩ := hT u hu
    have hz2 := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support u)
    have heq : p.toSubgraph.neighborSet u = H.neighborSet u :=
      Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) (by omega) (Set.toFinite _)
    have hwu : w ∈ p.toSubgraph.neighborSet u := by
      rw [heq]; exact hadj.symm
    exact (p.toSubgraph.adj_comm _ _).mp hwu
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  omega

/-- Lemma L1: in an MRH graph on ≥ 3 vertices every vertex has degree ≥ 3. -/
theorem three_le_degree {G : SimpleGraph V} (hG : MRH G) (hcard : 3 ≤ Fintype.card V) (v : V) :
    3 ≤ G.degree v := by
  have hdeg : (G.neighborSet v).ncard = G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have h0 : 2 ≤ G.degree v := by
    have hH := hG ∅ ⟨Set.empty_subset _, by simp⟩
    rw [deleteEdges_empty] at hH
    have := two_le_ncard_of_isHamiltonian hH hcard v
    omega
  obtain ⟨w, hw⟩ : ∃ w, G.Adj v w := (G.degree_pos_iff_exists_adj v).mp (by omega)
  have hm : IsEdgeMatching G {s(v, w)} := by
    refine ⟨?_, ?_⟩
    · intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact hw
    · intro e he f hf _ _ _; rw [Set.mem_singleton_iff] at he hf; rw [he, hf]
  have h2 := two_le_ncard_of_isHamiltonian (hG _ hm) hcard v
  have hsub : (G.deleteEdges {s(v, w)}).neighborSet v ⊆ ↑((G.neighborFinset v).erase w) := by
    intro x hx
    rw [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff] at hx
    rw [coe_erase, Set.mem_sdiff, coe_neighborFinset, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨hx.1, ?_⟩
    rintro rfl; exact hx.2 rfl
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, card_erase_of_mem ((G.mem_neighborFinset v w).mpr hw),
    card_neighborFinset_eq_degree] at hc
  omega

/-- Counting step behind Corollary A′: if δ ≥ 3 and no vertex has ≥ 3 neighbours of degree 3,
then 6|E| ≥ 10|V|, i.e. |E| ≥ 5n/3. (Pure double counting; Lemma A supplies the hypothesis.) -/
theorem ten_card_le_six_edges (G : SimpleGraph V) (hδ : ∀ v, 3 ≤ G.degree v)
    (hA : ∀ w, ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card ≤ 2) :
    10 * Fintype.card V ≤ 6 * G.edgeFinset.card := by
  set S := (univ : Finset V).filter (fun u => G.degree u = 3) with hS
  -- double count pairs (w, u) with u ∈ S adjacent to w
  have hdc : ∑ w, ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card = 3 * S.card := by
    have e1 : ∀ w, ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card
        = ∑ u, (if G.Adj w u ∧ G.degree u = 3 then 1 else 0) := by
      intro w
      have : (G.neighborFinset w).filter (fun u => G.degree u = 3)
          = univ.filter (fun u => G.Adj w u ∧ G.degree u = 3) := by ext u; simp
      rw [this, card_eq_sum_ones, sum_filter]
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ u, (∑ w, (if G.Adj w u ∧ G.degree u = 3 then 1 else 0)) =
        if G.degree u = 3 then 3 else 0 := by
      intro u
      by_cases hu : G.degree u = 3
      · simp only [hu, and_true, if_true]
        rw [← sum_filter, ← card_eq_sum_ones]
        have : (univ.filter fun w => G.Adj w u) = G.neighborFinset u := by
          ext w; simp [G.adj_comm]
        rw [this, card_neighborFinset_eq_degree, hu]
      · simp [hu]
    simp_rw [e2]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hS2 : 3 * S.card ≤ 2 * Fintype.card V := by
    rw [← hdc]
    calc ∑ w, ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card
        ≤ ∑ _w : V, 2 := sum_le_sum (fun w _ => hA w)
      _ = 2 * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hdeg : 4 * Fintype.card V ≤ ∑ v, G.degree v + S.card := by
    have : ∀ v, 4 ≤ G.degree v + (if G.degree v = 3 then 1 else 0) := by
      intro v; have := hδ v; split_ifs with h <;> omega
    calc 4 * Fintype.card V = ∑ _v : V, 4 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v, (G.degree v + (if G.degree v = 3 then 1 else 0)) := sum_le_sum (fun v _ => this v)
      _ = ∑ v, G.degree v + S.card := by
        rw [sum_add_distrib, hS, card_eq_sum_ones, sum_filter]
  rw [sum_degrees_eq_twice_card_edges] at hdeg
  omega

/-- Corollary: an MRH graph (n ≥ 3) satisfying the conclusion of Lemma A has ≥ 5n/3 edges. -/
theorem mrh_edges_of_lemmaA {G : SimpleGraph V} (hG : MRH G) (hcard : 3 ≤ Fintype.card V)
    (hA : ∀ w, ((G.neighborFinset w).filter (fun u => G.degree u = 3)).card ≤ 2) :
    10 * Fintype.card V ≤ 6 * G.edgeFinset.card :=
  ten_card_le_six_edges G (three_le_degree hG hcard) hA

end CymanDzido

/-
  Kernel-friendly certificate checker for rooted robustness.

  Graphs are given by an explicit edge list `El : List (Fin n × Fin n)` (each pair ordered
  `a < b`). Matchings of the graph are enumerated by the structurally recursive
  `matchingsOf`, and each one is paired with a candidate Hamiltonian path. All checks are
  `Bool` functions with no `Finset`/`Sym2` computation, so they can be closed by
  `decide +kernel` (no `native_decide`).
-/
import CymanDzidoDisproof.Robust

open SimpleGraph

namespace CymanDzido

variable {n : ℕ}

/-- Adjacency in the graph with edge list `El`. -/
def adjL (El : List (Fin n × Fin n)) (a b : Fin n) : Bool :=
  decide (a ≠ b) && (decide ((a, b) ∈ El) || decide ((b, a) ∈ El))

/-- The simple graph with edge list `El`. -/
def ofList (El : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := adjL El a b = true
  symm := ⟨fun a b h => by
    simp only [adjL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun a h => by simp [adjL] at h⟩

instance (El : List (Fin n × Fin n)) : DecidableRel (ofList El).Adj :=
  fun a b => inferInstanceAs (Decidable (adjL El a b = true))

lemma ofList_adj {El : List (Fin n × Fin n)} {a b : Fin n} :
    (ofList El).Adj a b ↔ a ≠ b ∧ ((a, b) ∈ El ∨ (b, a) ∈ El) := by
  show adjL El a b = true ↔ _
  simp [adjL]

/-- At most `El.length` edges. -/
theorem ncard_ofList_le (El : List (Fin n × Fin n)) :
    (ofList El).edgeSet.ncard ≤ El.length := by
  classical
  have hsub : (ofList El).edgeSet ⊆
      ((El.map (fun p => s(p.1, p.2))).toFinset : Set (Sym2 (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, ofList_adj] at he
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases he.2 with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Sym2.eq_swap⟩
  calc (ofList El).edgeSet.ncard
      ≤ ((El.map (fun p => s(p.1, p.2))).toFinset : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (El.map (fun p => s(p.1, p.2))).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (El.map (fun p => s(p.1, p.2))).length := List.toFinset_card_le _
    _ = El.length := List.length_map _

/-! ### Enumerating matchings -/

/-- Two edges are vertex-disjoint. -/
def disjB (e f : Fin n × Fin n) : Bool :=
  decide (e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

/-- All sub-lists of `l` that are matchings (fuel-based, structurally recursive). -/
def matchingsAux : ℕ → List (Fin n × Fin n) → List (List (Fin n × Fin n))
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, e :: es =>
      matchingsAux k es ++ (matchingsAux k (es.filter (disjB e))).map (e :: ·)

def matchingsOf (l : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  matchingsAux l.length l

/-- Completeness: every "matching-shaped" filter of `l` is enumerated. -/
theorem filter_mem_matchingsAux (P : Fin n × Fin n → Bool) :
    ∀ (k : ℕ) (l : List (Fin n × Fin n)), l.length ≤ k → l.Nodup →
      (∀ e ∈ l, ∀ f ∈ l, P e = true → P f = true → e ≠ f → disjB e f = true) →
      l.filter P ∈ matchingsAux k l := by
  intro k
  induction k with
  | zero =>
    intro l hl _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [matchingsAux]
  | succ k ih =>
    intro l hl hnd hP
    match l with
    | [] => simp [matchingsAux]
    | e :: es =>
      have hnd' := List.nodup_cons.mp hnd
      have hles : es.length ≤ k := by simp at hl; omega
      by_cases he : P e = true
      · -- e is chosen
        have key : es.filter P = (es.filter (disjB e)).filter P := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro x hx
          by_cases hPx : P x = true
          · have hne : e ≠ x := fun h => hnd'.1 (h ▸ hx)
            have := hP e (by simp) x (by simp [hx]) he hPx hne
            simp [hPx, this]
          · simp [hPx]
        have hsub : (es.filter (disjB e)).length ≤ k :=
          (List.length_filter_le _ _).trans hles
        have ih' := ih (es.filter (disjB e)) hsub (hnd'.2.filter _)
          (fun x hx y hy hPx hPy hxy =>
            hP x (by simp [(List.mem_filter.mp hx).1])
              y (by simp [(List.mem_filter.mp hy).1]) hPx hPy hxy)
        rw [List.filter_cons_of_pos he, key]
        simp only [matchingsAux, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, ih', rfl⟩
      · have ih' := ih es hles hnd'.2
          (fun x hx y hy => hP x (by simp [hx]) y (by simp [hy]))
        rw [List.filter_cons_of_neg he]
        simp only [matchingsAux, List.mem_append]
        exact Or.inl ih'

/-! ### Path certificates -/

/-- Consecutive vertices are adjacent and the edge is not in the matching `L`. -/
def chainB (El L : List (Fin n × Fin n)) : List (Fin n) → Bool
  | x :: y :: rest =>
      adjL El x y && !(decide ((x, y) ∈ L) || decide ((y, x) ∈ L)) && chainB El L (y :: rest)
  | _ => true

def validPath (El L : List (Fin n × Fin n)) (s t : Fin n) (p : List (Fin n)) : Bool :=
  decide (p.head? = some s) && decide (p.getLast? = some t) && decide (p.length = n) &&
    decide p.Nodup && chainB El L p

/-- Pair each enumerated matching with its certificate path. -/
def checkZip (El : List (Fin n × Fin n)) (s t : Fin n) :
    List (List (Fin n × Fin n)) → List (List (Fin n)) → Bool
  | [], _ => true
  | m :: ms, p :: ps => validPath El m s t p && checkZip El s t ms ps
  | _ :: _, [] => false

lemma checkZip_spec {El : List (Fin n × Fin n)} {s t : Fin n} :
    ∀ (ms : List (List (Fin n × Fin n))) (ps : List (List (Fin n))),
      checkZip El s t ms ps = true → ∀ m ∈ ms, ∃ p, validPath El m s t p = true
  | [], _, _ => by simp
  | m :: ms, p :: ps, h => by
    simp only [checkZip, Bool.and_eq_true] at h
    intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact ⟨p, h.1⟩
    · exact checkZip_spec ms ps h.2 m' hm'
  | _ :: _, [], h => by simp [checkZip] at h

lemma chainB_spec {El L : List (Fin n × Fin n)} :
    ∀ p : List (Fin n), chainB El L p = true →
      p.IsChain (fun x y => adjL El x y = true ∧ (x, y) ∉ L ∧ (y, x) ∉ L)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | x :: y :: rest, h => by
    simp only [chainB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at h
    exact List.IsChain.cons_cons ⟨h.1.1, h.1.2.1, h.1.2.2⟩ (chainB_spec (y :: rest) h.2)

/-- **Kernel certificate ⇒ robustness.** -/
theorem isRobust_ofList (El : List (Fin n × Fin n)) (s t : Fin n) (ps : List (List (Fin n)))
    (hord : (El.all fun p => decide (p.1 < p.2)) = true)
    (hnd : El.Nodup) (hst : s ≠ t) (hnadj : adjL El s t = false)
    (hcheck : checkZip El s t (matchingsOf El) ps = true) :
    IsRobust (ofList El) s t := by
  classical
  refine ⟨hst, fun h => by simp [show adjL El s t = true from h] at hnadj, ?_⟩
  intro M hM
  have hord' : ∀ p ∈ El, p.1 < p.2 := by
    intro p hp; simpa using (List.all_eq_true.mp hord) p hp
  let P : Fin n × Fin n → Bool := fun e => decide (s(e.1, e.2) ∈ M)
  let L := El.filter P
  have hL : L ∈ matchingsOf El := by
    refine filter_mem_matchingsAux P El.length El le_rfl hnd ?_
    intro e he f hf hPe hPf hne
    simp only [P, decide_eq_true_eq] at hPe hPf
    simp only [disjB, decide_eq_true_eq]
    have he1 := hord' e he
    have hf1 := hord' f hf
    have key : ∀ v, v ∈ s(e.1, e.2) → v ∈ s(f.1, f.2) → False := by
      intro v hve hvf
      have heq := hM.2 _ hPe _ hPf v hve hvf
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext h1 h2)
      · rw [h1] at he1; rw [h2] at he1  -- f.2 < f.1, contradiction
        exact absurd hf1 (not_lt.mpr he1.le)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · exact key e.1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    · exact key e.1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    · exact key e.2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    · exact key e.2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  obtain ⟨p, hp⟩ := checkZip_spec _ ps hcheck L hL
  simp only [validPath, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hs, ht⟩, hlen⟩, hnodup⟩, hch⟩ := hp
  refine hasHamiltonianPath_of_chain p hs ht (by simpa using hlen) hnodup ?_
  refine List.IsChain.imp ?_ (chainB_spec p hch)
  intro x y ⟨hadj, hxy, hyx⟩
  refine (deleteEdges_adj).mpr ⟨hadj, fun hm => ?_⟩
  have hadj' := (ofList_adj (El := El)).mp hadj
  rcases hadj'.2 with h | h
  · exact hxy (List.mem_filter.mpr ⟨h, by simp [P, hm]⟩)
  · exact hyx (List.mem_filter.mpr ⟨h, by simp [P, Sym2.eq_swap ▸ hm]⟩)

end CymanDzido

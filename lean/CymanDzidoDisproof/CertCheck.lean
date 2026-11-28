/-
  Certificate checker for rooted robustness of finite gadgets,
  Hamiltonian cycles from vertex lists, and the relative (`On`) form of
  robustness used by the gluing theorem.

  The Finset-based checker `isRobust_of_certs` is no longer used by any gadget
  (superseded by the kernel checker in ListCheck.lean); this file is kept for
  `IsRobustOn`, `isRobustOn_map` and `isHamiltonian_of_cycle_chain`.
-/
import CymanDzidoDisproof.Robust

open SimpleGraph

namespace CymanDzido

/-! ### Computable certificate predicates -/

/-- Vertex-disjointness of a finite set of edges, as a computable `Bool`. -/
def isMatchingBool {n : ℕ} (M : Finset (Sym2 (Fin n))) : Bool :=
  decide (∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f)

def validCert {n : ℕ} (E : Finset (Sym2 (Fin n))) (s t : Fin n)
    (c : Finset (Sym2 (Fin n)) × List (Fin n)) : Bool :=
  let M := c.1
  let p := c.2
  decide (M ⊆ E) &&
    isMatchingBool M &&
    decide (p.length = n) &&
    decide (p.head? = some s) &&
    decide (p.getLast? = some t) &&
    decide p.Nodup &&
    decide (p.IsChain fun a b => s(a, b) ∈ E ∧ s(a, b) ∉ M)

lemma validCert_spec {n : ℕ} {E : Finset (Sym2 (Fin n))} {s t : Fin n}
    {M : Finset (Sym2 (Fin n))} {p : List (Fin n)}
    (h : validCert E s t (M, p) = true) :
    M ⊆ E ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f) ∧
      p.length = n ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧
      p.IsChain (fun a b => s(a, b) ∈ E ∧ s(a, b) ∉ M) := by
  simp only [validCert, isMatchingBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

lemma chain_deleteEdges {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {M : Finset (Sym2 (Fin n))} {p : List (Fin n)}
    (hch : p.IsChain fun a b => s(a, b) ∈ G.edgeFinset ∧ s(a, b) ∉ M) :
    p.IsChain (G.deleteEdges (M : Set (Sym2 (Fin n)))).Adj := by
  refine List.IsChain.imp ?_ hch
  intro a b ⟨hmem, hnot⟩
  refine (SimpleGraph.deleteEdges_adj).mpr ?_
  exact ⟨SimpleGraph.mem_edgeFinset.mp hmem, hnot⟩

/-- A complete, valid list of matching certificates proves `IsRobust`.
`E` is an explicit listing of the edges of `G` (no loops). -/
theorem isRobust_of_certs {n : ℕ} (G : SimpleGraph (Fin n))
    (s t : Fin n) (E : Finset (Sym2 (Fin n)))
    (hE : ∀ a b : Fin n, G.Adj a b ↔ s(a, b) ∈ E ∧ a ≠ b)
    (certs : List (Finset (Sym2 (Fin n)) × List (Fin n)))
    (hvalid : certs.all (validCert E s t) = true)
    (hcomplete : E.powerset.filter (fun M => isMatchingBool M) =
        (certs.map (·.1)).toFinset)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hsne : s ≠ t) (hnonadj : ¬ G.Adj s t) :
    IsRobust G s t := by
  refine ⟨hsne, hnonadj, ?_⟩
  intro M hM
  classical
  have hME : M ⊆ (E : Set (Sym2 (Fin n))) := by
    intro e he
    exact Sym2.inductionOn e (fun a b he => (hE a b).mp (hM.1 he) |>.1) he
  have hfin : M.Finite := (Set.toFinite (E : Set (Sym2 (Fin n)))).subset hME
  let Mf : Finset (Sym2 (Fin n)) := hfin.toFinset
  have hmemMf : ∀ e, e ∈ Mf ↔ e ∈ M := fun e => hfin.mem_toFinset
  have hsub : Mf ⊆ E := by
    intro e he
    exact hME ((hmemMf e).mp he)
  have hmatch : isMatchingBool Mf = true := by
    simp only [isMatchingBool, decide_eq_true_eq]
    intro e he f hf v hve hvf
    exact hM.2 e ((hmemMf e).mp he) f ((hmemMf f).mp hf) v hve hvf
  have hpow : Mf ∈ E.powerset.filter (fun N => isMatchingBool N) := by
    simp [Finset.mem_filter, Finset.mem_powerset, hsub, hmatch]
  have hcerts : Mf ∈ (certs.map (·.1)).toFinset := by
    rwa [← hcomplete]
  obtain ⟨c, hc, hceq⟩ : ∃ c ∈ certs, c.1 = Mf := by
    simpa [List.mem_map] using (List.mem_toFinset).mp hcerts
  have hv : validCert E s t c = true :=
    (List.all_eq_true.mp hvalid) c hc
  obtain ⟨p, hp⟩ : ∃ p, c = (Mf, p) := ⟨c.2, by cases c; subst hceq; rfl⟩
  subst hp
  have hspec := validCert_spec hv
  have hch : p.IsChain (G.deleteEdges M).Adj := by
    have hset : (Mf : Set (Sym2 (Fin n))) = M := by
      ext e; exact hmemMf e
    refine List.IsChain.imp ?_ hspec.2.2.2.2.2.2
    intro a b ⟨hmem, hnot⟩
    have hab : a ≠ b := by
      intro heq
      have hmem' : s(a, a) ∈ E := by simpa [heq] using hmem
      exact hdiag _ hmem' (by simp [Sym2.isDiag_iff_proj_eq])
    refine (SimpleGraph.deleteEdges_adj).mpr ⟨(hE a b).mpr ⟨hmem, hab⟩, ?_⟩
    intro hm
    have : s(a, b) ∈ (Mf : Set (Sym2 (Fin n))) := by rwa [hset]
    exact hnot this
  have hlen : p.length = Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using hspec.2.2.1
  exact hasHamiltonianPath_of_chain p hspec.2.2.2.1 hspec.2.2.2.2.1 hlen
    hspec.2.2.2.2.2.1 hch

open Classical

/-! ### Hamiltonian cycle from a cyclic vertex list -/

theorem isHamiltonian_of_cycle_chain {V : Type*} [Fintype V] {G : SimpleGraph V} {s : V}
    (l : List V) (hs : l.head? = some s)
    (hlen : l.length = Fintype.card V) (hnodup : l.Nodup)
    (hadj : l.IsChain G.Adj)
    (hclose : ∃ last, l.getLast? = some last ∧ G.Adj last s)
    (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨last, hlast, hcl⟩ := hclose
  cases l with
  | nil =>
    simp at hs
  | cons head rest =>
    have hs' : head = s := by simpa using hs
    have hrest_ne : rest ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have ht' : rest.getLastD head = last := by
      cases rest with
      | nil => exact (hrest_ne rfl).elim
      | cons _ _ => simpa [List.getLast?, List.getLastD] using hlast
    let p := walkOfChainFrom head rest hadj
    have hsupp : p.support = head :: rest := support_walkOfChainFrom head rest hadj
    have p_len : p.length + 1 = Fintype.card V := by
      have := Walk.length_support p
      simp only [hsupp, List.length_cons, hlen] at this
      omega
    have hadj_close : G.Adj (rest.getLastD head) head := by
      rw [ht', hs']; exact hcl
    let q : G.Walk head head := p.append (Walk.cons hadj_close Walk.nil)
    have q_len : q.length = Fintype.card V := by
      simp [q, Walk.length_append, Walk.length_cons, Walk.length_nil, p_len]
    have q_supp : q.support = (head :: rest) ++ [head] := by
      simp [q, Walk.support_append, Walk.support_cons, Walk.support_nil, hsupp]
    intro _
    refine ⟨head, q, ?_⟩
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨?_, q_len⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    have q_not_nil : ¬ q.Nil := by
      intro hn
      have : q.length = 0 := Walk.length_eq_zero_iff.mpr hn
      omega
    have tail_supp : q.tail.support = rest ++ [head] := by
      rw [Walk.support_tail_of_not_nil q q_not_nil, q_supp]
      simp
    refine (Walk.isPath_def _).2 ?_
    rw [tail_supp]
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnodup
    refine List.Nodup.append hrest (List.nodup_singleton _) ?_
    intro x hx hx2
    have : x = head := List.mem_singleton.mp hx2
    exact hnot (this ▸ hx)

/-! ### Relative robustness on a vertex subset -/

/-- A Hamiltonian `s`–`t` path whose support is exactly the finite set `S`. -/
def HasHamiltonianPathOn {V : Type*} (G : SimpleGraph V) (s t : V) (S : Finset V) : Prop :=
  ∃ p : G.Walk s t, p.IsPath ∧ {v | v ∈ p.support} = (S : Set V)

def IsRobustOn {V : Type*} [Fintype V] (G : SimpleGraph V) (s t : V) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∈ S ∧ s ≠ t ∧ ¬ G.Adj s t ∧
    ∀ M : Set (Sym2 V), IsEdgeMatching G M →
      HasHamiltonianPathOn (G.deleteEdges M) s t S

theorem hasHamiltonianPathOn_mono {V : Type*} {G G' : SimpleGraph V} (hLE : G ≤ G')
    {s t : V} {S : Finset V} (hp : HasHamiltonianPathOn G s t S) :
    HasHamiltonianPathOn G' s t S := by
  obtain ⟨p, hpth, hsup⟩ := hp
  refine ⟨p.mapLe hLE, (Walk.isPath_mapLe hLE).mpr hpth, ?_⟩
  rw [Walk.support_mapLe_eq_support, hsup]

theorem isRobust_isRobustOn_univ {V : Type*} [Fintype V] {G : SimpleGraph V} {s t : V}
    (h : IsRobust G s t) : IsRobustOn G s t Finset.univ := by
  refine ⟨Finset.mem_univ _, Finset.mem_univ _, h.1, h.2.1, ?_⟩
  intro M hM
  obtain ⟨p, hp⟩ := h.2.2 M hM
  refine ⟨p, hp.isPath, ?_⟩
  simpa using Walk.IsHamiltonian.setOfPred_support hp

lemma mem_sym2Map {α β : Type*} (f : α ↪ β) {v : α} {e : Sym2 α} (hv : v ∈ e) :
    f v ∈ f.sym2Map e :=
  Sym2.inductionOn e (fun a b hv => by
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
    rcases hv with rfl | rfl <;> simp) hv

/-- Push an `IsRobust` gadget forward along an embedding; the image is
`IsRobustOn` the image finset. -/
theorem isRobustOn_map {α β : Type*} [Fintype α] [Fintype β]
    (f : α ↪ β) (G : SimpleGraph α) {s t : α} (h : IsRobust G s t) :
    IsRobustOn (G.map f) (f s) (f t) (Finset.univ.map f) := by
  have hf : Function.Injective f := f.injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
  · exact hf.ne h.1
  · intro hadj
    rcases (SimpleGraph.map_adj f G (f s) (f t)).mp hadj with ⟨s', t', hsadj, hs', ht'⟩
    have hs0 : s' = s := hf hs'
    have ht0 : t' = t := hf ht'
    subst hs0; subst ht0
    exact h.2.1 hsadj
  · intro M' hM'
    let M : Set (Sym2 α) := { e | f.sym2Map e ∈ M' }
    have hM : IsEdgeMatching G M := by
      refine ⟨?_, ?_⟩
      · intro e he
        have him : f.sym2Map e ∈ (G.map f).edgeSet := hM'.1 he
        have : f.sym2Map e ∈ f.sym2Map '' G.edgeSet := by
          rwa [← SimpleGraph.edgeSet_map f G]
        rcases this with ⟨e0, he0, heq⟩
        have : e0 = e := (f.sym2Map).injective heq
        exact this ▸ he0
      · intro e he e2 he2 v hve hvf
        have : f.sym2Map e = f.sym2Map e2 :=
          hM'.2 (f.sym2Map e) he (f.sym2Map e2) he2 (f v)
            (mem_sym2Map f hve) (mem_sym2Map f hvf)
        exact (f.sym2Map).injective this
    obtain ⟨p, hp⟩ := h.2.2 M hM
    let φ : G.deleteEdges M →g (G.map f).deleteEdges M' :=
      { toFun := f
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨(SimpleGraph.map_adj f G (f a) (f b)).mpr ⟨a, b, hab.1, rfl, rfl⟩, ?_⟩
          intro hmem
          exact hab.2 hmem }
    refine ⟨p.map φ, (Walk.isPath_map_iff_of_injective (f := φ) hf).mpr hp.isPath, ?_⟩
    rw [Walk.support_map]
    -- {v | v ∈ p.support.map f} = (Finset.univ.map f : Set β)
    ext x
    simp only [List.mem_map, Set.mem_ofPred, Finset.coe_map, Finset.coe_univ, Set.mem_image,
      Set.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, hp.mem_support a, rfl⟩

end CymanDzido

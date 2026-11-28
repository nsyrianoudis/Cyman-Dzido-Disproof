/-
  Rooted robustness, Hamiltonian paths from lists, and the colouring ⇔ MRH equivalence.
-/
import CymanDzido.Basic

open SimpleGraph Classical

set_option linter.unusedSectionVars false

namespace CymanDzido

variable {V : Type*} [Fintype V]

/-- A Hamiltonian `s`–`t` path in `G`. -/
def HasHamiltonianPath (G : SimpleGraph V) (s t : V) : Prop :=
  ∃ p : G.Walk s t, p.IsHamiltonian

/-- Hamiltonian paths are monotone under adding edges. -/
theorem hasHamiltonianPath_mono {G G' : SimpleGraph V} (hLE : G ≤ G') {s t : V}
    (hp : HasHamiltonianPath G s t) : HasHamiltonianPath G' s t := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨p.mapLe hLE, fun x => ?_⟩
  have hs : (p.mapLe hLE).support = p.support := Walk.support_mapLe_eq_support hLE p
  rw [hs]
  exact hp x

/-- Rooted robustness, as used in Theorem T: every matching of `G` leaves a Hamiltonian
`s`–`t` path, and `s`, `t` are distinct and nonadjacent. -/
def IsRobust (G : SimpleGraph V) (s t : V) : Prop :=
  s ≠ t ∧ ¬ G.Adj s t ∧
    ∀ M : Set (Sym2 V), IsEdgeMatching G M → HasHamiltonianPath (G.deleteEdges M) s t

theorem hasHamiltonianPath_delete_mono {G : SimpleGraph V} {M M' : Set (Sym2 V)} {s t : V}
    (hMM : M ⊆ M') (hp : HasHamiltonianPath (G.deleteEdges M') s t) :
    HasHamiltonianPath (G.deleteEdges M) s t := by
  refine hasHamiltonianPath_mono ?_ hp
  intro a b hab
  rw [deleteEdges_adj] at hab ⊢
  exact ⟨hab.1, fun hm => hab.2 (hMM hm)⟩

/-! ### Walks from an `IsChain` list of vertices -/

section WalkOfChain
variable {G : SimpleGraph V}

private theorem consAdj {x y : V} {rest : List V} (hadj : List.IsChain G.Adj (x :: y :: rest)) :
    G.Adj x y := by
  have hx := (List.isChain_cons (R := G.Adj) (x := x) (l := y :: rest)).mp hadj |>.1
  exact hx y (by simp)

private theorem consChain {x y : V} {rest : List V} (hadj : List.IsChain G.Adj (x :: y :: rest)) :
    List.IsChain G.Adj (y :: rest) :=
  (List.isChain_cons (R := G.Adj) (x := x) (l := y :: rest)).mp hadj |>.2

/-- A walk that starts at `x` and then follows the vertices of `l`. Ends at `l.getLastD x`. -/
def walkOfChainFrom : ∀ (x : V) (l : List V), List.IsChain G.Adj (x :: l) →
    G.Walk x (l.getLastD x)
  | x, [], _ => Walk.nil
  | x, y :: rest, hadj =>
    (Walk.cons (consAdj hadj) (walkOfChainFrom y rest (consChain hadj))).copy rfl
      (by cases rest <;> simp [List.getLastD])

lemma support_walkOfChainFrom :
    ∀ (x : V) (l : List V) (hadj : List.IsChain G.Adj (x :: l)),
      (walkOfChainFrom x l hadj).support = x :: l
  | x, [], _ => Walk.support_nil
  | x, y :: rest, hadj => by
    rw [walkOfChainFrom, Walk.support_copy, Walk.support_cons,
      support_walkOfChainFrom y rest (consChain hadj)]

/-- If `l` is a chain of pairwise-adjacent vertices, visits every vertex exactly once,
and runs from `s` to `t`, it is a Hamiltonian `s`–`t` path. -/
theorem hasHamiltonianPath_of_chain {G : SimpleGraph V} {s t : V}
    (l : List V) (hs : l.head? = some s) (ht : l.getLast? = some t)
    (hlen : l.length = Fintype.card V) (hnodup : l.Nodup)
    (hadj : l.IsChain G.Adj) : HasHamiltonianPath G s t := by
  match l with
  | [] => simp at hs
  | head :: rest =>
    have hs' : head = s := by simpa using hs
    have ht' : rest.getLastD head = t := by
      cases rest with
      | nil => simpa [List.getLast?] using ht
      | cons _ _ => simpa [List.getLast?, List.getLastD] using ht
    -- rewrite the goal to the head/rest form, avoiding `subst` deleting names
    have hpath : HasHamiltonianPath G head (rest.getLastD head) := by
      refine ⟨walkOfChainFrom head rest hadj, ?_⟩
      refine Walk.IsPath.isHamiltonian_of_mem ?_ ?_
      · exact (Walk.isPath_def _).2 (by simpa [support_walkOfChainFrom] using hnodup)
      · intro w
        have hcard : (head :: rest).toFinset.card = Fintype.card V := by
          rw [List.toFinset_card_of_nodup hnodup, hlen]
        have : w ∈ (head :: rest).toFinset := by
          rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ w
        simpa [support_walkOfChainFrom, List.mem_toFinset] using this
    convert hpath
    · exact hs'.symm
    · exact ht'.symm

end WalkOfChain

/-! ### Colouring definition ⇔ MRH -/

/-- A red P₃: two distinct red edges sharing a vertex (a path on 3 vertices). -/
def HasRedP3 (red : Set (Sym2 V)) : Prop :=
  ∃ a b c : V, a ≠ c ∧ s(a, b) ∈ red ∧ s(b, c) ∈ red

/-- The arrowing relation F → (P₃, Cₙ) on |V| vertices: every 2-colouring of E(F) has a red P₃
or a blue Hamiltonian cycle (i.e. a blue Cₙ). -/
def ArrowsP3Cn (G : SimpleGraph V) : Prop :=
  ∀ red : Set (Sym2 V), red ⊆ G.edgeSet → HasRedP3 red ∨ (G.deleteEdges red).IsHamiltonian

lemma other_end {x : V} {e : Sym2 V} (h : x ∈ e) : ∃ y, e = s(x, y) :=
  Sym2.inductionOn e (fun a b h => by
    simp only [Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩) h

lemma not_hasRedP3_iff_matching {G : SimpleGraph V} {red : Set (Sym2 V)}
    (hred : red ⊆ G.edgeSet) :
    ¬ HasRedP3 red ↔ IsEdgeMatching G red := by
  constructor
  · intro hnone
    refine ⟨hred, ?_⟩
    intro e he f hf v hve hvf
    by_contra hne
    obtain ⟨x, hx⟩ := other_end hve
    obtain ⟨y, hy⟩ := other_end hvf
    have hxy : x ≠ y := fun hxy =>
      hne (hx.trans ((congrArg (fun z : V => s(v, z)) hxy).trans hy.symm))
    have hx' : s(x, v) ∈ red := by
      have : e = s(x, v) := hx.trans Sym2.eq_swap
      exact this ▸ he
    have hy' : s(v, y) ∈ red := hy ▸ hf
    exact hnone ⟨x, v, y, hxy, hx', hy'⟩
  · rintro ⟨_, hdisj⟩ ⟨a, b, c, hac, hab, hbc⟩
    have heq : s(a, b) = s(b, c) := hdisj _ hab _ hbc b (by simp) (by simp)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨hac', _⟩
    · exact hac (ha.trans hb)
    · exact hac hac'

/-- F → (P₃, Cₙ) if and only if F is matching-robust Hamiltonian. -/
theorem arrowsP3Cn_iff_mrh {G : SimpleGraph V} : ArrowsP3Cn G ↔ MRH G := by
  constructor
  · intro h M hM
    have : ¬ HasRedP3 M := (not_hasRedP3_iff_matching hM.1).mpr hM
    exact (h M hM.1).resolve_left this
  · intro hM red hred
    by_cases hP : HasRedP3 red
    · exact Or.inl hP
    · exact Or.inr (hM red ((not_hasRedP3_iff_matching hred).mp hP))

end CymanDzido

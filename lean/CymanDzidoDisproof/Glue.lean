/-
  General gluing: series composition (`rob_series`, `rob_chain`), closing (`rob_close`,
  via `mrh_glue2`), Theorem T for a list of r ≥ 2 gadgets (`theoremT_cycle`), and the
  all-n upper bound a(n) ≤ 2n − 3 for n ≥ 17 with a witness (`exists_mrh_two_mul_sub_three`,
  `exists_arrows_two_mul_sub_three`, `minMRHEdges_set_nonempty`, `minMRHEdges_le`).
  The vertex count n = r(P3, C_n) is the paper's Theorem 2 (FLPS 1974), cited, not formalized.

  Gadgets A (7 vertices, 11 edges), B (8, 13) and G12 (12, 20) are kernel-checked
  (`decide +kernel`, no `native_decide`). Every n ≥ 17 is a sum of gadget contributions
  6 (A), 7 (B), 11 (G12) with total deficit ≥ 3, so no ladders are needed.
-/
import CymanDzidoDisproof.TheoremT
import CymanDzidoDisproof.KGadgetA
import CymanDzidoDisproof.KGadgetB
import CymanDzidoDisproof.KGadgetG12

open SimpleGraph Classical

set_option linter.unusedSectionVars false

namespace CymanDzido

section Abstract
variable {V : Type*} [Fintype V]

/-- An `IsRobustOn` gadget whose vertex set is everything is `IsRobust`. -/
theorem isRobust_of_isRobustOn_univ {G : SimpleGraph V} {s t : V}
    (h : IsRobustOn G s t Finset.univ) : IsRobust G s t := by
  refine ⟨h.2.2.1, h.2.2.2.1, ?_⟩
  intro M hM
  obtain ⟨p, hp, hsup⟩ := h.2.2.2.2 M hM
  refine ⟨p, hp.isHamiltonian_of_mem ?_⟩
  intro w
  have : w ∈ ({v | v ∈ p.support} : Set V) := by rw [hsup]; simp
  exact this

/-- **Series composition.** Two robust gadgets sharing exactly one vertex `u` form a
robust gadget between the outer terminals. -/
theorem isRobustOn_series {G1 G2 : SimpleGraph V} {s u t : V} {S T : Finset V}
    (hcap : S ∩ T = {u})
    (hS1 : ∀ a b, G1.Adj a b → b ∈ S) (hT2 : ∀ a b, G2.Adj a b → a ∈ T)
    (h1 : IsRobustOn G1 s u S) (h2 : IsRobustOn G2 u t T) :
    IsRobustOn (G1 ⊔ G2) s t (S ∪ T) := by
  have hmemST : ∀ x, x ∈ S → x ∈ T → x = u := by
    intro x hS hT
    have : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hS, hT⟩
    rw [hcap] at this; exact Finset.mem_singleton.mp this
  have hsT : s ∉ T := fun h => h1.2.2.1 (hmemST s h1.1 h)
  have htS : t ∉ S := fun h => h2.2.2.1 (hmemST t h h2.2.1).symm
  refine ⟨Finset.mem_union_left _ h1.1, Finset.mem_union_right _ h2.2.1, ?_, ?_, ?_⟩
  · intro hst; exact htS (hst ▸ h1.1)
  · intro hadj
    rcases (sup_adj _ _ _ _).mp hadj with h | h
    · exact htS (hS1 _ _ h)
    · exact hsT (hT2 _ _ h)
  · intro M hM
    have hM1 := matching_restrict (le_sup_left : G1 ≤ G1 ⊔ G2) M hM
    have hM2 := matching_restrict (le_sup_right : G2 ≤ G1 ⊔ G2) M hM
    obtain ⟨p1, hp1, hs1⟩ := h1.2.2.2.2 _ hM1
    obtain ⟨p2, hp2, hs2⟩ := h2.2.2.2.2 _ hM2
    let q1 := p1.mapLe (delete_le_restrict (le_sup_left : G1 ≤ G1 ⊔ G2) M)
    let q2 := p2.mapLe (delete_le_restrict (le_sup_right : G2 ≤ G1 ⊔ G2) M)
    have hq1 : q1.support = p1.support := Walk.support_mapLe_eq_support _ _
    have hq2 : q2.support = p2.support := Walk.support_mapLe_eq_support _ _
    have mem1 : ∀ x, x ∈ p1.support ↔ x ∈ S := by
      intro x; have := congrArg (x ∈ ·) hs1; simpa using this
    have mem2 : ∀ x, x ∈ p2.support ↔ x ∈ T := by
      intro x; have := congrArg (x ∈ ·) hs2; simpa using this
    refine ⟨q1.append q2, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, hq1, hq2]
      have hn1 := (Walk.isPath_def _).mp hp1
      have hn2 := (Walk.isPath_def _).mp hp2
      have hcons : p2.support = u :: p2.support.tail := (Walk.cons_tail_support p2).symm
      have hn2' : (u :: p2.support.tail).Nodup := hcons ▸ hn2
      rw [List.nodup_append]
      refine ⟨hn1, (List.nodup_cons.mp hn2').2, ?_⟩
      intro a ha b hb hab
      subst hab
      have haT : a ∈ T := (mem2 a).mp (by rw [hcons]; exact List.mem_cons_of_mem _ hb)
      have := hmemST a ((mem1 a).mp ha) haT
      subst this
      exact (List.nodup_cons.mp hn2').1 hb
    · ext x
      simp only [Set.mem_ofPred_eq, Walk.mem_support_append_iff, hq1, hq2, mem1, mem2,
        Finset.coe_union, Set.mem_union, Finset.mem_coe]

end Abstract

/-! ### Robust gadgets on `Fin (c+1)` with terminals `0` and `last` -/

/-- A robust gadget with `c + 1` vertices, terminals `0`, `c`, and at most `e` edges. -/
def Rob (c e : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin (c + 1)), IsRobust H 0 (Fin.last c) ∧ H.edgeSet.ncard ≤ e

lemma ncard_map_le {α β : Type*} [Fintype α] (f : α ↪ β) (H : SimpleGraph α) :
    (H.map f).edgeSet.ncard ≤ H.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map]
  exact Set.ncard_image_le (Set.toFinite _)

lemma ncard_sup_le {β : Type*} (G1 G2 : SimpleGraph β) :
    (G1 ⊔ G2).edgeSet.ncard ≤ G1.edgeSet.ncard + G2.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_le _ _

lemma mem_map_of_adj_left {α β : Type*} [Fintype α] (f : α ↪ β) (H : SimpleGraph α) {a b : β}
    (h : (H.map f).Adj a b) : a ∈ Finset.univ.map f := by
  obtain ⟨a', b', _, rfl, rfl⟩ := (SimpleGraph.map_adj f H a b).mp h
  exact Finset.mem_map_of_mem _ (Finset.mem_univ _)

lemma mem_map_of_adj_right {α β : Type*} [Fintype α] (f : α ↪ β) (H : SimpleGraph α) {a b : β}
    (h : (H.map f).Adj a b) : b ∈ Finset.univ.map f :=
  mem_map_of_adj_left f H (h.symm)

/-- Series composition on `Fin`: `Rob c₁ e₁ → Rob c₂ e₂ → Rob (c₁+c₂) (e₁+e₂)`. -/
theorem rob_series {c1 e1 c2 e2 : ℕ} (h1 : Rob c1 e1) (h2 : Rob c2 e2) :
    Rob (c1 + c2) (e1 + e2) := by
  obtain ⟨H1, r1, n1⟩ := h1
  obtain ⟨H2, r2, n2⟩ := h2
  let f1 : Fin (c1 + 1) ↪ Fin (c1 + c2 + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f2 : Fin (c2 + 1) ↪ Fin (c1 + c2 + 1) :=
    ⟨fun i => ⟨c1 + i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let u : Fin (c1 + c2 + 1) := ⟨c1, by omega⟩
  have memS : ∀ x : Fin (c1 + c2 + 1), x ∈ Finset.univ.map f1 ↔ x.val ≤ c1 := by
    intro x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; show (i : ℕ) ≤ c1; have := i.isLt; omega
    · intro hx; exact ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
  have memT : ∀ x : Fin (c1 + c2 + 1), x ∈ Finset.univ.map f2 ↔ c1 ≤ x.val := by
    intro x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; show c1 ≤ c1 + (i : ℕ); omega
    · intro hx; exact ⟨⟨x.val - c1, by omega⟩, Fin.ext (show c1 + (x.val - c1) = x.val by omega)⟩
  have hr1 := isRobustOn_map f1 H1 r1
  have hr2 := isRobustOn_map f2 H2 r2
  have e10 : f1 0 = 0 := Fin.ext (show ((0 : Fin (c1 + 1)) : ℕ) = ((0 : Fin (c1 + c2 + 1)) : ℕ) by simp)
  have e1l : f1 (Fin.last c1) = u := Fin.ext (show ((Fin.last c1 : Fin (c1 + 1)) : ℕ) = c1 by simp)
  have e20 : f2 0 = u := Fin.ext (show c1 + ((0 : Fin (c2 + 1)) : ℕ) = c1 by simp)
  have e2l : f2 (Fin.last c2) = Fin.last (c1 + c2) :=
    Fin.ext (show c1 + ((Fin.last c2 : Fin (c2 + 1)) : ℕ) = c1 + c2 by simp)
  rw [e10, e1l] at hr1
  rw [e20, e2l] at hr2
  have hcap : Finset.univ.map f1 ∩ Finset.univ.map f2 = {u} := by
    ext x
    rw [Finset.mem_inter, memS, memT, Finset.mem_singleton, Fin.ext_iff]
    simp only [u]; omega
  have hcover : Finset.univ.map f1 ∪ Finset.univ.map f2 = Finset.univ := by
    ext x
    rw [Finset.mem_union, memS, memT]
    simp only [Finset.mem_univ, iff_true]; omega
  have hser := isRobustOn_series (by convert hcap)
    (fun a b h => mem_map_of_adj_right f1 H1 h) (fun a b h => mem_map_of_adj_left f2 H2 h)
    hr1 hr2
  have hser2 : IsRobustOn (H1.map f1 ⊔ H2.map f2) 0 (Fin.last (c1 + c2)) Finset.univ := by
    convert hser using 1
    symm
    apply Finset.eq_univ_of_forall
    intro v
    have hv : v ∈ Finset.univ.map f1 ∪ Finset.univ.map f2 := by
      rw [Finset.mem_union, memS, memT]; omega
    convert hv
  refine ⟨H1.map f1 ⊔ H2.map f2, isRobust_of_isRobustOn_univ hser2, ?_⟩
  calc (H1.map f1 ⊔ H2.map f2).edgeSet.ncard
      ≤ (H1.map f1).edgeSet.ncard + (H2.map f2).edgeSet.ncard := ncard_sup_le _ _
    _ ≤ H1.edgeSet.ncard + H2.edgeSet.ncard :=
        Nat.add_le_add (ncard_map_le f1 H1) (ncard_map_le f2 H2)
    _ ≤ e1 + e2 := Nat.add_le_add n1 n2

/-- **Closing a cycle (Theorem T, r = 2 step).** Two robust gadgets glued at both
terminals give an MRH graph on `c₁ + c₂` vertices. -/
theorem rob_close {c1 e1 c2 e2 : ℕ} (h1 : Rob c1 e1) (h2 : Rob c2 e2)
    (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (h3 : 3 ≤ c1 + c2) :
    ∃ G : SimpleGraph (Fin (c1 + c2)), MRH G ∧ G.edgeSet.ncard ≤ e1 + e2 := by
  obtain ⟨H1, r1, n1⟩ := h1
  obtain ⟨H2, r2, n2⟩ := h2
  let f1 : Fin (c1 + 1) ↪ Fin (c1 + c2) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let g2 : Fin (c2 + 1) → Fin (c1 + c2) := fun i =>
    ⟨if i.val = c2 then 0 else c1 + i.val, by split <;> omega⟩
  have g2inj : Function.Injective g2 := by
    intro a b h
    have h' := congrArg Fin.val h
    simp only [g2] at h'
    apply Fin.ext
    split at h' <;> split at h' <;> omega
  let f2 : Fin (c2 + 1) ↪ Fin (c1 + c2) := ⟨g2, g2inj⟩
  let x : Fin (c1 + c2) := ⟨0, by omega⟩
  let y : Fin (c1 + c2) := ⟨c1, by omega⟩
  have memS : ∀ v : Fin (c1 + c2), v ∈ Finset.univ.map f1 ↔ v.val ≤ c1 := by
    intro v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; show (i : ℕ) ≤ c1; have := i.isLt; omega
    · intro hv; exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
  have memT : ∀ v : Fin (c1 + c2), v ∈ Finset.univ.map f2 ↔ (c1 ≤ v.val ∨ v.val = 0) := by
    intro v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      show c1 ≤ (if i.val = c2 then 0 else c1 + i.val) ∨
        (if i.val = c2 then 0 else c1 + i.val) = 0
      split <;> omega
    · rintro (hv | hv)
      · refine ⟨⟨v.val - c1, by omega⟩, Fin.ext ?_⟩
        show (if v.val - c1 = c2 then 0 else c1 + (v.val - c1)) = v.val
        have := v.isLt
        split <;> omega
      · refine ⟨Fin.last c2, Fin.ext ?_⟩
        show (if c2 = c2 then 0 else c1 + c2) = v.val
        simp [hv]
  have hr1 := isRobustOn_map f1 H1 r1
  have hr2 := isRobustOn_map f2 H2 r2
  have e10 : f1 0 = x := Fin.ext (show ((0 : Fin (c1 + 1)) : ℕ) = 0 by simp)
  have e1l : f1 (Fin.last c1) = y := Fin.ext (show ((Fin.last c1 : Fin (c1 + 1)) : ℕ) = c1 by simp)
  have e20 : f2 0 = y := Fin.ext (show (if ((0 : Fin (c2 + 1)) : ℕ) = c2 then 0
      else c1 + ((0 : Fin (c2 + 1)) : ℕ)) = c1 by simp; omega)
  have e2l : f2 (Fin.last c2) = x := Fin.ext (show (if ((Fin.last c2 : Fin (c2 + 1)) : ℕ) = c2
      then 0 else c1 + ((Fin.last c2 : Fin (c2 + 1)) : ℕ)) = 0 by simp)
  rw [e10, e1l] at hr1
  rw [e20, e2l] at hr2
  have hcap : Finset.univ.map f1 ∩ Finset.univ.map f2 = {x, y} := by
    ext v
    rw [Finset.mem_inter, memS, memT, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.ext_iff]
    simp only [x, y]; omega
  have hcover : Finset.univ.map f1 ∪ Finset.univ.map f2 = Finset.univ := by
    ext v
    rw [Finset.mem_union, memS, memT]
    simp only [Finset.mem_univ, iff_true]; omega
  have hxy : x ≠ y := by
    intro h; have := congrArg Fin.val h; simp only [x, y] at this; omega
  refine ⟨H1.map f1 ⊔ H2.map f2, ?_, ?_⟩
  · exact mrh_glue2 hxy (by convert hcap) (by convert hcover) le_sup_left le_sup_right
      hr1 hr2 (by simp [Fintype.card_fin]; omega)
  · calc (H1.map f1 ⊔ H2.map f2).edgeSet.ncard
        ≤ (H1.map f1).edgeSet.ncard + (H2.map f2).edgeSet.ncard := ncard_sup_le _ _
      _ ≤ H1.edgeSet.ncard + H2.edgeSet.ncard :=
          Nat.add_le_add (ncard_map_le f1 H1) (ncard_map_le f2 H2)
      _ ≤ e1 + e2 := Nat.add_le_add n1 n2

/-- A robust gadget has at least two vertices (its terminals are distinct). -/
lemma one_le_of_rob {c e : ℕ} (h : Rob c e) : 1 ≤ c := by
  obtain ⟨H, r, _⟩ := h
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact absurd (Fin.ext (by simp)) r.1
  · exact hc

/-- Series composition of a nonempty list of robust gadgets. -/
theorem rob_chain : ∀ (l : List (ℕ × ℕ)), l ≠ [] → (∀ p ∈ l, Rob p.1 p.2) →
    Rob (l.map Prod.fst).sum (l.map Prod.snd).sum
  | [], h, _ => absurd rfl h
  | [p], _, hl => by simpa using hl p (by simp)
  | p :: q :: rest, _, hl => by
    have ih := rob_chain (q :: rest) (by simp) (fun x hx => hl x (by simp [hx]))
    have := rob_series (hl p (by simp)) ih
    simpa [List.map_cons, List.sum_cons] using this

/-- **Theorem T for a general number r ≥ 2 of gadgets.** A list of `r = l.length ≥ 2`
robust gadgets (gadget `i` has `c_i + 1` vertices, terminals `0` and `c_i`, and at most
`e_i` edges) glued into a cycle, terminal to terminal, is an MRH graph on `Σ c_i`
vertices with at most `Σ e_i` edges. (Edge count is an upper bound; it is exact when
the gadget bounds are exact, since the gadgets share no edges.) -/
theorem theoremT_cycle (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, Rob p.1 p.2)
    (hr : 2 ≤ l.length) (h3 : 3 ≤ (l.map Prod.fst).sum) :
    ∃ G : SimpleGraph (Fin (l.map Prod.fst).sum), MRH G ∧
      G.edgeSet.ncard ≤ (l.map Prod.snd).sum := by
  match l, hl, hr, h3 with
  | p :: q :: rest, hl, _, h3 =>
    have hp := hl p (by simp)
    have hch := rob_chain (q :: rest) (by simp) (fun x hx => hl x (by simp [hx]))
    have h3' : 3 ≤ p.1 + ((q :: rest).map Prod.fst).sum := by simpa using h3
    obtain ⟨G, hG, hc⟩ := rob_close hp hch (one_le_of_rob hp) (one_le_of_rob hch) h3'
    have hsum : ((p :: q :: rest).map Prod.fst).sum = p.1 + ((q :: rest).map Prod.fst).sum := by
      simp
    have hsum2 : ((p :: q :: rest).map Prod.snd).sum = p.2 + ((q :: rest).map Prod.snd).sum := by
      simp
    rw [hsum, hsum2]
    exact ⟨G, hG, hc⟩

/-! ### Base gadgets (kernel-checked) -/

theorem rob_A : Rob 6 11 := ⟨ofList edgesA, gadgetA_isRobust, gadgetA_ncard⟩
theorem rob_B : Rob 7 13 := ⟨ofList edgesB, gadgetB_isRobust, gadgetB_ncard⟩
theorem rob_G12 : Rob 11 20 := ⟨ofList edgesG12, gadgetG12_isRobust, gadgetG12_ncard⟩

/-- Every `n ≥ 17` splits into two robust gadget chains with total deficit ≥ 3. -/
theorem exists_split (n : ℕ) (hn : 17 ≤ n) :
    ∃ c1 e1 c2 e2, Rob c1 e1 ∧ Rob c2 e2 ∧ 1 ≤ c1 ∧ 1 ≤ c2 ∧ c1 + c2 = n ∧
      e1 + e2 + 3 ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n ≤ 22
    · interval_cases n
      · exact ⟨11, 20, 6, 11, rob_G12, rob_A, by omega, by omega, rfl, by omega⟩
      · exact ⟨12, 22, 6, 11, rob_series rob_A rob_A, rob_A, by omega, by omega, rfl, by omega⟩
      · exact ⟨12, 22, 7, 13, rob_series rob_A rob_A, rob_B, by omega, by omega, rfl, by omega⟩
      · exact ⟨13, 24, 7, 13, rob_series rob_A rob_B, rob_B, by omega, by omega, rfl, by omega⟩
      · exact ⟨14, 26, 7, 13, rob_series rob_B rob_B, rob_B, by omega, by omega, rfl, by omega⟩
      · exact ⟨11, 20, 11, 20, rob_G12, rob_G12, by omega, by omega, rfl, by omega⟩
    · obtain ⟨c1, e1, c2, e2, r1, r2, h1, h2, hsum, he⟩ := ih (n - 6) (by omega) (by omega)
      exact ⟨c1 + 6, e1 + 11, c2, e2, rob_series r1 rob_A, r2, by omega, h2, by omega,
        by omega⟩

/-- **For every n ≥ 17 there is an MRH graph on n vertices with at most 2n − 3 edges.** -/
theorem exists_mrh_two_mul_sub_three (n : ℕ) (hn : 17 ≤ n) :
    ∃ G : SimpleGraph (Fin n), MRH G ∧ G.edgeSet.ncard ≤ 2 * n - 3 := by
  obtain ⟨c1, e1, c2, e2, r1, r2, h1, h2, hsum, he⟩ := exists_split n hn
  subst hsum
  obtain ⟨G, hG, hc⟩ := rob_close r1 r2 h1 h2 (by omega)
  exact ⟨G, hG, by omega⟩

/-- Same, stated with the Ramsey arrow F → (P₃, Cₙ). -/
theorem exists_arrows_two_mul_sub_three (n : ℕ) (hn : 17 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ArrowsP3Cn G ∧ G.edgeSet.ncard ≤ 2 * n - 3 := by
  obtain ⟨G, hG, hc⟩ := exists_mrh_two_mul_sub_three n hn
  exact ⟨G, arrowsP3Cn_iff_mrh.mpr hG, hc⟩

/-- a(n): the least number of edges of an MRH graph on `n` vertices. -/
noncomputable def minMRHEdges (n : ℕ) : ℕ :=
  sInf { m | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    MRH G ∧ G.edgeFinset.card = m }

/-- **a(n) ≤ 2n − 3 for every n ≥ 17.** In particular Conjecture 8's lower bound fails. -/
theorem minMRHEdges_le (n : ℕ) (hn : 17 ≤ n) : minMRHEdges n ≤ 2 * n - 3 := by
  obtain ⟨G, hG, hc⟩ := exists_mrh_two_mul_sub_three n hn
  have hcard : G.edgeFinset.card = G.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hmem : G.edgeFinset.card ∈ { m | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      MRH G ∧ G.edgeFinset.card = m } := ⟨G, inferInstance, hG, rfl⟩
  unfold minMRHEdges
  exact (Nat.sInf_le hmem).trans (hcard ▸ hc)

/-- The set in the `sInf` defining `minMRHEdges n` is nonempty for `n ≥ 17`
(so `minMRHEdges_le` is not a vacuous `sInf ∅ = 0` statement): it contains a value `≤ 2n − 3`. -/
theorem minMRHEdges_set_nonempty (n : ℕ) (hn : 17 ≤ n) :
    ∃ m ≤ 2 * n - 3, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      MRH G ∧ G.edgeFinset.card = m := by
  obtain ⟨G, hG, hc⟩ := exists_mrh_two_mul_sub_three n hn
  have hcard : G.edgeFinset.card = G.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  exact ⟨G.edgeFinset.card, hcard ▸ hc, G, inferInstance, hG, rfl⟩

theorem a17_le_31 : minMRHEdges 17 ≤ 31 := minMRHEdges_le 17 (by norm_num)
theorem a18_le_33 : minMRHEdges 18 ≤ 33 := minMRHEdges_le 18 (by norm_num)
theorem a19_le_35 : minMRHEdges 19 ≤ 35 := minMRHEdges_le 19 (by norm_num)

end CymanDzido

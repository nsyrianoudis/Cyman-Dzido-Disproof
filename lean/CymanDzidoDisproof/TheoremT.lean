/-
  Theorem T: a cycle of robust gadgets is matching-robust Hamiltonian.

  The original write-up stated r ≥ 3. The same concatenation argument works
  for r = 2: two internally disjoint Hamiltonian s–t paths between the same
  two hubs form a single cycle. The only extra hypothesis needed, relative
  to r ≥ 3, is r ≥ 2 itself (the hubs must be pairwise distinct; r = 1 would
  identify s with t, contradicting robustness).

  This file proves the r = 2 (`mrh_glue2`) and r = 3 (`mrh_glue3`) cases for arbitrary
  vertex types. The general case, a list of r ≥ 2 gadgets glued into a cycle, is
  `theoremT_cycle` in Glue.lean (series composition `rob_series` + closing with `mrh_glue2`).
-/
import CymanDzidoDisproof.CertCheck

open SimpleGraph Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CymanDzido

variable {V : Type*} [Fintype V]

/-! ### List lemmas -/

lemma eq_dropLast_concat {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : l = l.dropLast ++ [a] := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

lemma isChain_concat_at {α : Type*} {R : α → α → Prop} {l r : List α}
    (hl : l.IsChain R) (hr : r.IsChain R)
    (hne_l : l ≠ []) (hne_r : r ≠ [])
    (hmeet : l.getLast? = r.head?) :
    (l ++ r.tail).IsChain R := by
  obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil hne_r
  have hlast : l.getLast? = some y := by simpa [List.head?] using hmeet
  simp only [List.tail_cons]
  cases rest with
  | nil => simpa using hl
  | cons z zs =>
    have hR : R y z := (List.isChain_cons_cons.mp hr).1
    have hrest : List.IsChain R (z :: zs) := (List.isChain_cons_cons.mp hr).2
    have hl_eq : l = l.dropLast ++ [y] := eq_dropLast_concat hlast
    have : l ++ z :: zs = l.dropLast ++ y :: z :: zs := by
      rw [hl_eq, List.append_assoc]; simp
    rw [this]
    exact List.isChain_append_cons_cons.mpr ⟨by simpa [← hl_eq] using hl, hR, hrest⟩

lemma support_head {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    p.support.head? = some s := by
  cases p <;> simp [Walk.support]

lemma support_getLast {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    p.support.getLast? = some t := by
  induction p with
  | nil => simp [Walk.support]
  | cons h q ih =>
    cases q with
    | nil => simp [Walk.support]
    | cons _ _ => simpa [Walk.support, List.getLast?] using ih

lemma support_ne_nil {G : SimpleGraph V} {s t : V} (p : G.Walk s t) :
    p.support ≠ [] := by
  cases p <;> simp [Walk.support]

lemma matching_restrict {G G0 : SimpleGraph V} (hLE : G0 ≤ G)
    (M : Set (Sym2 V)) (hM : IsEdgeMatching G M) :
    IsEdgeMatching G0 (M ∩ G0.edgeSet) :=
  ⟨Set.inter_subset_right, fun e he f hf v hve hvf => hM.2 e he.1 f hf.1 v hve hvf⟩

lemma delete_le_restrict {G G0 : SimpleGraph V} (hLE : G0 ≤ G) (M : Set (Sym2 V)) :
    G0.deleteEdges (M ∩ G0.edgeSet) ≤ G.deleteEdges M := by
  intro a b hab
  rw [deleteEdges_adj] at hab ⊢
  exact ⟨hLE hab.1, fun h => hab.2 ⟨h, (mem_edgeSet (G := G0)).mpr hab.1⟩⟩

lemma support_length_eq {G : SimpleGraph V} {s t : V} {S : Finset V}
    {p : G.Walk s t} (hp : p.IsPath) (h : {v | v ∈ p.support} = (S : Set V)) :
    p.support.length = S.card := by
  have htf : p.support.toFinset = S := by
    ext v
    constructor
    · intro hv
      have : v ∈ {w | w ∈ p.support} := List.mem_toFinset.mp hv
      rw [h] at this
      exact this
    · intro hv
      have : v ∈ {w | w ∈ p.support} := by
        rw [h]; exact hv
      exact List.mem_toFinset.mpr this
  rw [← List.toFinset_card_of_nodup ((Walk.isPath_def _).mp hp), htf]

lemma two_le_card_of_mem {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : 2 ≤ S.card :=
  Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩

lemma tail_getLast? {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) (hlen : 2 ≤ l.length) : l.tail.getLast? = some a := by
  cases l with
  | nil => simp at hlen
  | cons _ rest =>
    have : rest ≠ [] := by
      intro he; subst he; simp at hlen
    cases rest with
    | nil => simp at this
    | cons _ _ => simpa [List.getLast?] using h

lemma getLast_dropLast_adj {α : Type*} {R : α → α → Prop} {l : List α} {a last : α}
    (hl : l.IsChain R) (hL : l = l.dropLast ++ [a])
    (hlast : l.dropLast.getLast? = some last) : R last a := by
  have hl_eq : l.dropLast = l.dropLast.dropLast ++ [last] := eq_dropLast_concat hlast
  have : l = l.dropLast.dropLast ++ last :: a :: ([] : List α) := by
    rw [hL, hl_eq, List.append_assoc]; simp
  rw [this] at hl
  exact (List.isChain_append_cons_cons.mp hl).2.1


lemma not_mem_dropLast_of_getLast {α : Type*} {l : List α} {a : α}
    (hn : l.Nodup) (h : l.getLast? = some a) : a ∉ l.dropLast := by
  have hf : l = l.dropLast ++ [a] := eq_dropLast_concat h
  have hn' : (l.dropLast ++ [a]).Nodup := hf ▸ hn
  have hd : List.Disjoint l.dropLast [a] := (List.nodup_append'.mp hn').2.2
  intro ha
  exact hd ha (List.mem_singleton.mpr rfl)

lemma isChain_of_snoc {α : Type*} {R : α → α → Prop} {l : List α} {a : α}
    (h : (l ++ [a]).IsChain R) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy : (x :: y :: (ys ++ [a])).IsChain R := by simpa using h
      have hy := (List.isChain_cons_cons.mp hxy).1
      have hrest := (List.isChain_cons_cons.mp hxy).2
      exact List.isChain_cons_cons.mpr ⟨hy, ih (by simpa using hrest)⟩

/-! ### Theorem T, r = 2 -/

theorem mrh_glue2 {G G0 G1 : SimpleGraph V} {x y : V} {S T : Finset V}
    (hxne : x ≠ y)
    (hcap : S ∩ T = {x, y})
    (hcover : S ∪ T = Finset.univ)
    (hle0 : G0 ≤ G) (hle1 : G1 ≤ G)
    (hr0 : IsRobustOn G0 x y S) (hr1 : IsRobustOn G1 y x T)
    (h3 : 3 ≤ Fintype.card V) : MRH G := by
  intro M hM
  have hM0 := matching_restrict hle0 M hM
  have hM1 := matching_restrict hle1 M hM
  obtain ⟨p0, hp0path, hp0sup⟩ := hr0.2.2.2.2 (M ∩ G0.edgeSet) hM0
  obtain ⟨p1, hp1path, hp1sup⟩ := hr1.2.2.2.2 (M ∩ G1.edgeSet) hM1
  let q0 := p0.mapLe (delete_le_restrict hle0 M)
  let q1 := p1.mapLe (delete_le_restrict hle1 M)
  have hq0path : q0.IsPath := (Walk.isPath_mapLe _).mpr hp0path
  have hq1path : q1.IsPath := (Walk.isPath_mapLe _).mpr hp1path
  have hq0sup : {v | v ∈ q0.support} = (S : Set V) := by
    rw [Walk.support_mapLe_eq_support]; exact hp0sup
  have hq1sup : {v | v ∈ q1.support} = (T : Set V) := by
    rw [Walk.support_mapLe_eq_support]; exact hp1sup
  have h0head : q0.support.head? = some x := support_head q0
  have h0last : q0.support.getLast? = some y := support_getLast q0
  have h1head : q1.support.head? = some y := support_head q1
  have h1last : q1.support.getLast? = some x := support_getLast q1
  have h0nodup : q0.support.Nodup := (Walk.isPath_def _).mp hq0path
  have h1nodup : q1.support.Nodup := (Walk.isPath_def _).mp hq1path
  have h0ch : q0.support.IsChain (G.deleteEdges M).Adj := Walk.isChain_adj_support q0
  have h1ch : q1.support.IsChain (G.deleteEdges M).Adj := Walk.isChain_adj_support q1
  have h0ne : q0.support ≠ [] := support_ne_nil q0
  have h1ne : q1.support ≠ [] := support_ne_nil q1
  let L := q0.support ++ q1.support.tail
  have hLch : L.IsChain (G.deleteEdges M).Adj :=
    isChain_concat_at h0ch h1ch h0ne h1ne (h0last.trans h1head.symm)
  have hxy : ({x, y} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hxne]
  have hV : Fintype.card V = S.card + T.card - 2 := by
    have : (S ∪ T).card = Fintype.card V := by rw [hcover, Finset.card_univ]
    have : (S ∪ T).card = S.card + T.card - 2 := by
      rw [Finset.card_union, hcap, hxy]
    omega
  have hlen0 : q0.support.length = S.card := support_length_eq hq0path hq0sup
  have hlen1 : q1.support.length = T.card := support_length_eq hq1path hq1sup
  have hT2 : 2 ≤ T.card := two_le_card_of_mem hr1.2.1 hr1.1 hxne
  have h1len2 : 2 ≤ q1.support.length := by
    rw [hlen1]; exact hT2
  have htail_ne : q1.support.tail ≠ [] := by
    cases h1e : q1.support with
    | nil => exact (h1ne h1e).elim
    | cons b rest =>
      intro hnil
      have hrest : rest = [] := by simpa [h1e] using hnil
      subst hrest
      have hlen : q1.support.length = 1 := by simp [h1e]
      rw [hlen] at h1len2
      exact Nat.not_succ_le_self 1 h1len2
  have hLlen : L.length = Fintype.card V + 1 := by
    have : L.length = q0.support.length + (q1.support.length - 1) := by
      simp [L, List.length_append, List.length_tail]
    omega
  have hLhead : L.head? = some x := by
    simp [L, List.head?_append, h0head]
  have hLlast : L.getLast? = some x := by
    have ht : q1.support.tail.getLast? = some x := tail_getLast? h1last h1len2
    simp [L, List.getLast?_append, ht]
  have hLform : L = L.dropLast ++ [x] := eq_dropLast_concat hLlast
  let l0 := L.dropLast
  have hform' : L = l0 ++ [x] := hLform
  have hl0len : l0.length = Fintype.card V := by
    have : L.length = l0.length + 1 := by
      rw [hform']; simp [List.length_append]
    omega
  have hl0head : l0.head? = some x := by
    cases hl : l0 with
    | nil =>
      have : L.length = 1 := by rw [hform', hl]; simp
      omega
    | cons a rest =>
      have ha : a = x := by
        have : L.head? = some a := by rw [hform', hl]; simp
        exact Option.some_injective _ (this.symm.trans hLhead)
      subst ha
      simp [hl]
  have hl0ch : l0.IsChain (G.deleteEdges M).Adj :=
    isChain_of_snoc (hform' ▸ hLch)
  have hl0last_ex : ∃ last, l0.getLast? = some last ∧ (G.deleteEdges M).Adj last x := by
    have hne : l0 ≠ [] := by
      intro he
      have : L.length = 1 := by rw [hform', he]; simp
      omega
    obtain ⟨last, hlast⟩ : ∃ last, l0.getLast? = some last :=
      Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
    exact ⟨last, hlast, getLast_dropLast_adj hLch hLform hlast⟩
  have hl0nodup : l0.Nodup := by
    have hsplit : l0 = q0.support ++ q1.support.tail.dropLast :=
      List.dropLast_append_of_ne_nil htail_ne
    have htail_nodup : q1.support.tail.Nodup := by
      cases h1e : q1.support with
      | nil =>
        exact (h1ne h1e).elim
      | cons b rest =>
        have hn : (b :: rest).Nodup := by simpa [h1e] using h1nodup
        exact (List.nodup_cons.mp hn).2
    have hmid_nodup : q1.support.tail.dropLast.Nodup :=
      htail_nodup.sublist (List.dropLast_sublist _)
    have hdisj : List.Disjoint q0.support q1.support.tail.dropLast := by
      intro v hv0 hv1
      have hvS : v ∈ S := by
        have : v ∈ {w | w ∈ q0.support} := hv0
        rw [hq0sup] at this
        exact this
      have hv_tail : v ∈ q1.support.tail := List.mem_of_mem_dropLast hv1
      have hvT : v ∈ T := by
        have : v ∈ q1.support := List.mem_of_mem_tail hv_tail
        have : v ∈ {w | w ∈ q1.support} := this
        rw [hq1sup] at this
        exact this
      have hvcap : v ∈ ({x, y} : Finset V) := by
        have : v ∈ S ∩ T := Finset.mem_inter.mpr ⟨hvS, hvT⟩
        rwa [hcap] at this
      have hcases : v = x ∨ v = y := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hvcap
      have hy_notin : y ∉ q1.support.tail := by
        have hcons : q1.support = y :: q1.support.tail := by
          cases h1e : q1.support with
          | nil => exact (h1ne h1e).elim
          | cons b rest =>
            have hb : b = y := by
              have hh := h1head; rw [h1e] at hh; simpa using hh
            rw [hb]
            rfl
        have hn : q1.support.Nodup := h1nodup
        rw [hcons] at hn
        exact (List.nodup_cons.mp hn).1
      have hx_notin : x ∉ q1.support.tail.dropLast :=
        not_mem_dropLast_of_getLast htail_nodup (tail_getLast? h1last h1len2)
      rcases hcases with rfl | rfl
      · exact hx_notin hv1
      · exact hy_notin (List.mem_of_mem_dropLast hv1)
    rw [hsplit]
    exact List.Nodup.append h0nodup hmid_nodup hdisj
  exact isHamiltonian_of_cycle_chain l0 hl0head hl0len hl0nodup hl0ch hl0last_ex h3


/-! ### Theorem T, r = 3 -/

/-- Intersection and covering hypotheses imply the vertex count of a 3-cycle of gadgets.
Left as a hypothesis of `mrh_glue3` in applications, where it is decided on a concrete `Fin n`. -/

theorem mrh_glue3 {G G0 G1 G2 : SimpleGraph V} {x y z : V} {S T U : Finset V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hST : S ∩ T = {y}) (hTU : T ∩ U = {z}) (hUS : U ∩ S = {x})
    (hcover : S ∪ T ∪ U = Finset.univ)
    (hcard : Fintype.card V = S.card + T.card + U.card - 3)
    (hle0 : G0 ≤ G) (hle1 : G1 ≤ G) (hle2 : G2 ≤ G)
    (hr0 : IsRobustOn G0 x y S) (hr1 : IsRobustOn G1 y z T) (hr2 : IsRobustOn G2 z x U)
    (h3 : 3 ≤ Fintype.card V) : MRH G := by
  intro M hM
  have hM0 := matching_restrict hle0 M hM
  have hM1 := matching_restrict hle1 M hM
  have hM2 := matching_restrict hle2 M hM
  obtain ⟨p0, hp0path, hp0sup⟩ := hr0.2.2.2.2 (M ∩ G0.edgeSet) hM0
  obtain ⟨p1, hp1path, hp1sup⟩ := hr1.2.2.2.2 (M ∩ G1.edgeSet) hM1
  obtain ⟨p2, hp2path, hp2sup⟩ := hr2.2.2.2.2 (M ∩ G2.edgeSet) hM2
  let q0 := p0.mapLe (delete_le_restrict hle0 M)
  let q1 := p1.mapLe (delete_le_restrict hle1 M)
  let q2 := p2.mapLe (delete_le_restrict hle2 M)
  have hq0path : q0.IsPath := (Walk.isPath_mapLe _).mpr hp0path
  have hq1path : q1.IsPath := (Walk.isPath_mapLe _).mpr hp1path
  have hq2path : q2.IsPath := (Walk.isPath_mapLe _).mpr hp2path
  have hq0sup : {v | v ∈ q0.support} = (S : Set V) := by
    rw [Walk.support_mapLe_eq_support]; exact hp0sup
  have hq1sup : {v | v ∈ q1.support} = (T : Set V) := by
    rw [Walk.support_mapLe_eq_support]; exact hp1sup
  have hq2sup : {v | v ∈ q2.support} = (U : Set V) := by
    rw [Walk.support_mapLe_eq_support]; exact hp2sup
  have h0head : q0.support.head? = some x := support_head q0
  have h0last : q0.support.getLast? = some y := support_getLast q0
  have h1head : q1.support.head? = some y := support_head q1
  have h1last : q1.support.getLast? = some z := support_getLast q1
  have h2head : q2.support.head? = some z := support_head q2
  have h2last : q2.support.getLast? = some x := support_getLast q2
  have h0nodup : q0.support.Nodup := (Walk.isPath_def _).mp hq0path
  have h1nodup : q1.support.Nodup := (Walk.isPath_def _).mp hq1path
  have h2nodup : q2.support.Nodup := (Walk.isPath_def _).mp hq2path
  have h0ch : q0.support.IsChain (G.deleteEdges M).Adj := Walk.isChain_adj_support q0
  have h1ch : q1.support.IsChain (G.deleteEdges M).Adj := Walk.isChain_adj_support q1
  have h2ch : q2.support.IsChain (G.deleteEdges M).Adj := Walk.isChain_adj_support q2
  have h0ne : q0.support ≠ [] := support_ne_nil q0
  have h1ne : q1.support ≠ [] := support_ne_nil q1
  have h2ne : q2.support ≠ [] := support_ne_nil q2
  have hlen0 : q0.support.length = S.card := support_length_eq hq0path hq0sup
  have hlen1 : q1.support.length = T.card := support_length_eq hq1path hq1sup
  have hlen2 : q2.support.length = U.card := support_length_eq hq2path hq2sup
  have hT2 : 2 ≤ T.card := two_le_card_of_mem hr1.1 hr1.2.1 hyz
  have hU2 : 2 ≤ U.card := two_le_card_of_mem hr2.1 hr2.2.1 hzx
  have h1len2 : 2 ≤ q1.support.length := by rw [hlen1]; exact hT2
  have h2len2 : 2 ≤ q2.support.length := by rw [hlen2]; exact hU2
  have h1tail_ne : q1.support.tail ≠ [] := by
    cases h1e : q1.support with
    | nil => exact (h1ne h1e).elim
    | cons b rest =>
      intro hnil
      have hrest : rest = [] := by simpa [h1e] using hnil
      subst hrest
      have : q1.support.length = 1 := by simp [h1e]
      rw [this] at h1len2
      exact Nat.not_succ_le_self 1 h1len2
  have h2tail_ne : q2.support.tail ≠ [] := by
    cases h2e : q2.support with
    | nil => exact (h2ne h2e).elim
    | cons b rest =>
      intro hnil
      have hrest : rest = [] := by simpa [h2e] using hnil
      subst hrest
      have : q2.support.length = 1 := by simp [h2e]
      rw [this] at h2len2
      exact Nat.not_succ_le_self 1 h2len2
  let L01 := q0.support ++ q1.support.tail
  have h01ch : L01.IsChain (G.deleteEdges M).Adj :=
    isChain_concat_at h0ch h1ch h0ne h1ne (h0last.trans h1head.symm)
  have h01ne : L01 ≠ [] := by
    intro h
    have : q0.support = [] ∧ q1.support.tail = [] := List.append_eq_nil_iff.mp h
    exact h0ne this.1
  have h01head : L01.head? = some x := by
    simp [L01, List.head?_append, h0head]
  have h01last : L01.getLast? = some z := by
    have ht : q1.support.tail.getLast? = some z := tail_getLast? h1last h1len2
    simp [L01, List.getLast?_append, ht]
  let L := L01 ++ q2.support.tail
  have hLch : L.IsChain (G.deleteEdges M).Adj :=
    isChain_concat_at h01ch h2ch h01ne h2ne (h01last.trans h2head.symm)
  have hLhead : L.head? = some x := by
    simp [L, List.head?_append, h01head]
  have hLlast : L.getLast? = some x := by
    have ht : q2.support.tail.getLast? = some x := tail_getLast? h2last h2len2
    simp [L, List.getLast?_append, ht]
  have hLlen : L.length = Fintype.card V + 1 := by
    have : L.length = q0.support.length + (q1.support.length - 1) + (q2.support.length - 1) := by
      simp [L, L01, List.length_append, List.length_tail]
      ac_rfl
    omega
  have hLform : L = L.dropLast ++ [x] := eq_dropLast_concat hLlast
  let l0 := L.dropLast
  have hform' : L = l0 ++ [x] := hLform
  have hl0len : l0.length = Fintype.card V := by
    have : L.length = l0.length + 1 := by rw [hform']; simp [List.length_append]
    omega
  have hl0head : l0.head? = some x := by
    cases hl : l0 with
    | nil =>
      have : L.length = 1 := by rw [hform', hl]; simp
      omega
    | cons a rest =>
      have ha : a = x := by
        have : L.head? = some a := by rw [hform', hl]; simp
        exact Option.some_injective _ (this.symm.trans hLhead)
      subst ha
      simp
  have hl0ch : l0.IsChain (G.deleteEdges M).Adj := isChain_of_snoc (hform' ▸ hLch)
  have hl0last_ex : ∃ last, l0.getLast? = some last ∧ (G.deleteEdges M).Adj last x := by
    have hne : l0 ≠ [] := by
      intro he
      have : L.length = 1 := by rw [hform', he]; simp
      omega
    obtain ⟨last, hlast⟩ : ∃ last, l0.getLast? = some last :=
      Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
    exact ⟨last, hlast, getLast_dropLast_adj hLch hLform hlast⟩
  -- nodup of l0: verts of L01 are S ∪ T, then U \ {z,x}
  have hl0nodup : l0.Nodup := by
    have hsplit : l0 = L01 ++ q2.support.tail.dropLast :=
      List.dropLast_append_of_ne_nil h2tail_ne
    have h01nodup : L01.Nodup := by
      have h1tail_nodup : q1.support.tail.Nodup := by
        cases h1e : q1.support with
        | nil => exact (h1ne h1e).elim
        | cons b rest =>
          have hn : (b :: rest).Nodup := by simpa [h1e] using h1nodup
          exact (List.nodup_cons.mp hn).2
      have hdisj01 : List.Disjoint q0.support q1.support.tail := by
        intro v hv0 hv1
        have hvS : v ∈ S := by
          have : v ∈ {w | w ∈ q0.support} := hv0
          rw [hq0sup] at this; exact this
        have hvT : v ∈ T := by
          have : v ∈ q1.support := List.mem_of_mem_tail hv1
          have : v ∈ {w | w ∈ q1.support} := this
          rw [hq1sup] at this; exact this
        have : v ∈ ({y} : Finset V) := by
          have : v ∈ S ∩ T := Finset.mem_inter.mpr ⟨hvS, hvT⟩
          rwa [hST] at this
        have hvy : v = y := by simpa using this
        have hy_notin : y ∉ q1.support.tail := by
          have hcons : q1.support = y :: q1.support.tail := by
            cases h1e : q1.support with
            | nil => exact (h1ne h1e).elim
            | cons b rest =>
              have hb : b = y := by
                have hh := h1head; rw [h1e] at hh; simpa using hh
              rw [hb]; rfl
          have hn := h1nodup
          rw [hcons] at hn
          exact (List.nodup_cons.mp hn).1
        have hv1y : y ∈ q1.support.tail := by rwa [hvy] at hv1
        exact hy_notin hv1y
      exact List.Nodup.append h0nodup h1tail_nodup hdisj01
    have h2tail_nodup : q2.support.tail.Nodup := by
      cases h2e : q2.support with
      | nil => exact (h2ne h2e).elim
      | cons b rest =>
        have hn : (b :: rest).Nodup := by simpa [h2e] using h2nodup
        exact (List.nodup_cons.mp hn).2
    have hmid_nodup : q2.support.tail.dropLast.Nodup :=
      h2tail_nodup.sublist (List.dropLast_sublist _)
    have hdisj : List.Disjoint L01 q2.support.tail.dropLast := by
      intro v hv01 hv2
      have hv_ST : v ∈ S ∪ T := by
        have : v ∈ L01 := hv01
        simp only [L01, List.mem_append] at this
        rcases this with h | h
        · have : v ∈ {w | w ∈ q0.support} := h
          rw [hq0sup] at this
          exact Finset.mem_union.mpr (Or.inl this)
        · have : v ∈ q1.support := List.mem_of_mem_tail h
          have : v ∈ {w | w ∈ q1.support} := this
          rw [hq1sup] at this
          exact Finset.mem_union.mpr (Or.inr this)
      have hvU : v ∈ U := by
        have : v ∈ q2.support.tail := List.mem_of_mem_dropLast hv2
        have : v ∈ q2.support := List.mem_of_mem_tail this
        have : v ∈ {w | w ∈ q2.support} := this
        rw [hq2sup] at this; exact this
      -- v ∈ (S ∪ T) ∩ U = (S ∩ U) ∪ (T ∩ U) = {x} ∪ {z}
      have : v = x ∨ v = z := by
        have hSU : v ∈ S → v ∈ U → v = x := by
          intro hS hU
          have : v ∈ U ∩ S := Finset.mem_inter.mpr ⟨hU, hS⟩
          rw [hUS] at this; simpa using this
        have hTU' : v ∈ T → v ∈ U → v = z := by
          intro hT hU
          have : v ∈ T ∩ U := Finset.mem_inter.mpr ⟨hT, hU⟩
          rw [hTU] at this; simpa using this
        rcases Finset.mem_union.mp hv_ST with hS | hT
        · exact Or.inl (hSU hS hvU)
        · exact Or.inr (hTU' hT hvU)
      have hz_notin : z ∉ q2.support.tail := by
        have hcons : q2.support = z :: q2.support.tail := by
          cases h2e : q2.support with
          | nil => exact (h2ne h2e).elim
          | cons b rest =>
            have hb : b = z := by
              have hh := h2head; rw [h2e] at hh; simpa using hh
            rw [hb]; rfl
        have hn := h2nodup
        rw [hcons] at hn
        exact (List.nodup_cons.mp hn).1
      have hx_notin : x ∉ q2.support.tail.dropLast :=
        not_mem_dropLast_of_getLast h2tail_nodup (tail_getLast? h2last h2len2)
      rcases this with rfl | rfl
      · exact hx_notin hv2
      · exact hz_notin (List.mem_of_mem_dropLast hv2)
    rw [hsplit]
    exact List.Nodup.append h01nodup hmid_nodup hdisj
  exact isHamiltonian_of_cycle_chain l0 hl0head hl0len hl0nodup hl0ch hl0last_ex h3

end CymanDzido

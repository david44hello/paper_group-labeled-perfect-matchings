/-
Word compilation: the perfect matchings of the graph built from a word correspond to the
assignments of its variables, and the ordered product is the value of the word.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Words

@[expose] public section

namespace GroupMatching

variable {ι : Type} {n : ι → ℕ} {Γ : Type} [DecidableEq ι]

namespace Letter

lemma ofVar_eq_some_iff (j : ι) (letter : Letter ι n Γ) (f : Fin (n j) → Γ) :
    letter.ofVar j = some f ↔ letter = Letter.var j f := by
  cases letter with
  | const g => simp [Letter.ofVar]
  | var i h =>
    unfold Letter.ofVar
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

end Letter

variable {W : List (Letter ι n Γ)}

/-- The occurrences of `j` are the positions of the letters of `j`. -/
lemma mem_occurrences_iff (j : ι) (pos : ℕ) (f : Fin (n j) → Γ) :
    (pos, f) ∈ occurrences W j ↔ W[pos]? = some (Letter.var j f) := by
  unfold occurrences
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨letter, i⟩, hmem, h⟩
    obtain ⟨f', hf', heq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [Letter.ofVar_eq_some_iff] at hf'
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    rw [hmem, hf']
  · intro h
    refine ⟨(Letter.var j f, pos), List.mem_zipIdx_iff_getElem?.mpr h, ?_⟩
    rw [(Letter.ofVar_eq_some_iff j _ f).mpr rfl]
    rfl

/-- Positions of occurrences are strictly increasing, hence determine the occurrence. -/
lemma nodup_map_fst_occurrences (j : ι) : ((occurrences W j).map Prod.fst).Nodup := by
  have hsub : ((occurrences W j).map Prod.fst).Sublist (W.zipIdx.map Prod.snd) := by
    unfold occurrences
    generalize W.zipIdx = L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.filterMap_cons, List.map_cons]
      cases h : a.1.ofVar j with
      | none => exact ih.cons _
      | some f => exact ih.cons_cons _
  refine hsub.nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

lemma occurrences_index_unique (j : ι) {s t : ℕ} (hs : s < (occurrences W j).length)
    (ht : t < (occurrences W j).length)
    (h : ((occurrences W j)[s]).1 = ((occurrences W j)[t]).1) : s = t := by
  have hnd := nodup_map_fst_occurrences (W := W) j
  refine (hnd.getElem_inj_iff (hi := by simpa using hs) (hj := by simpa using ht)).mp ?_
  simpa using h

namespace Compile

variable {G : ∀ j, Gadget (n j)} {matching : ∀ j, Fin (n j) → Finset (G j).E}

/-- What `assigned` returns is a private edge of an occurrence. -/
lemma assigned_eq_some {j : ι} {e : (G j).E} {pos : ℕ} {lab : Γ}
    (h : assigned G W j e = some (pos, lab)) :
    ∃ (t : ℕ) (ht : t < (occurrences W j).length) (k : Fin (n j)), (G j).slot t k = some e ∧
      pos = ((occurrences W j)[t]).1 ∧ lab = ((occurrences W j)[t]).2 k := by
  unfold assigned at h
  obtain ⟨occ, hocc, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with hslot
  obtain ⟨occ, t⟩ := occ
  rw [List.mem_zipIdx_iff_getElem?] at hocc
  obtain ⟨ht, hget⟩ := List.getElem?_eq_some_iff.mp hocc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨t, ht, k, hslot, by rw [hget]; exact h.1.symm, by rw [hget]; exact h.2.symm⟩

/-- `assigned` on a private edge of an occurrence. -/
lemma assigned_of_slot {j : ι} (valid : (G j).IsValid (matching j)) {e : (G j).E} {t : ℕ}
    (ht : t < (occurrences W j).length) {k : Fin (n j)} (hslot : (G j).slot t k = some e) :
    assigned G W j e = some (((occurrences W j)[t]).1, ((occurrences W j)[t]).2 k) := by
  cases h : assigned G W j e with
  | some value =>
    obtain ⟨pos, lab⟩ := value
    obtain ⟨t', ht', k', hslot', hpos, hlab⟩ := assigned_eq_some h
    obtain ⟨rfl, rfl⟩ := valid.slot_unique t' t k' k e hslot' hslot
    rw [hpos, hlab]
  | none =>
    unfold assigned at h
    rw [List.findSome?_eq_none_iff] at h
    have h1 := h ((occurrences W j)[t], t)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem ht))
    rw [List.findSome?_eq_none_iff] at h1
    have h2 := h1 k (List.mem_finRange k)
    simp [hslot] at h2

variable [Fintype ι]

/-- The matching of the built graph that corresponds to the assignment `y`. -/
def matchingOf (matching : ∀ j, Fin (n j) → Finset (G j).E) (y : ∀ j, Fin (n j)) :
    Finset (Edge G W) :=
  (Finset.univ.sigma fun j => matching j (y j)).disjSum Finset.univ

omit [DecidableEq ι] in
lemma inl_mem_matchingOf (y : ∀ j, Fin (n j)) (j : ι) (e : (G j).E) :
    (Sum.inl ⟨j, e⟩ : Edge G W) ∈ matchingOf matching y ↔ e ∈ matching j (y j) := by
  simp [matchingOf]

omit [DecidableEq ι] in
lemma inr_mem_matchingOf (y : ∀ j, Fin (n j)) (c : ConstPos W) :
    (Sum.inr c : Edge G W) ∈ matchingOf matching y := by
  simp [matchingOf]

omit [DecidableEq ι] [Fintype ι] in
lemma inl_vertex_mem_ends {j j' : ι} (v : (G j).V) (e : (G j').E) :
    (Sum.inl ⟨j, v⟩ : Vertex G W) ∈ (Compile.graph G W).ends (.inl ⟨j', e⟩) ↔
      ∃ h : j' = j, v ∈ (G j).graph.ends (h ▸ e) := by
  change _ ∈ ((G j').graph.ends e).map (fun v => (Sum.inl ⟨j', v⟩ : Vertex G W)) ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨u, hu, h⟩
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, h⟩
    exact ⟨v, h, rfl⟩

omit [DecidableEq ι] [Fintype ι] in
lemma inl_vertex_not_mem_const {j : ι} (v : (G j).V) (c : ConstPos W) :
    (Sum.inl ⟨j, v⟩ : Vertex G W) ∉ (Compile.graph G W).ends (.inr c) := by
  change _ ∉ s((Sum.inr (c, 0) : Vertex G W), Sum.inr (c, 1))
  simp

omit [DecidableEq ι] [Fintype ι] in
lemma inr_vertex_mem_ends (c : ConstPos W) (side : Fin 2) (edge : Edge G W) :
    (Sum.inr (c, side) : Vertex G W) ∈ (Compile.graph G W).ends edge ↔ edge = .inr c := by
  rcases edge with ⟨j, e⟩ | c'
  · change _ ∈ ((G j).graph.ends e).map (fun v => (Sum.inl ⟨j, v⟩ : Vertex G W)) ↔ _
    simp [Sym2.mem_map]
  · change _ ∈ s((Sum.inr (c', 0) : Vertex G W), Sum.inr (c', 1)) ↔ _
    rw [Sym2.mem_iff]
    constructor
    · rintro (h | h) <;>
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rw [h.1]
    · intro h
      obtain rfl := Sum.inr.inj h
      fin_cases side
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The perfect matchings of the built graph are exactly the `matchingOf y`. -/
lemma isPerfectMatching_iff (valid : ∀ j, (G j).IsValid (matching j)) (M : Finset (Edge G W)) :
    (Compile.graph G W).IsPerfectMatching M ↔ ∃ y, M = matchingOf matching y := by
  classical
  constructor
  · intro hM
    have restrict : ∀ j, ∃ k, matching j k
        = Finset.univ.filter (fun e => (Sum.inl ⟨j, e⟩ : Edge G W) ∈ M) := by
      intro j
      refine ((valid j).complete _).mp fun v => ?_
      obtain ⟨edge, ⟨hmem, hv⟩, huniq⟩ := hM (Sum.inl ⟨j, v⟩)
      rcases edge with ⟨j', e⟩ | c
      · obtain ⟨rfl, hv'⟩ := (inl_vertex_mem_ends v e).mp hv
        refine ⟨e, ⟨by simpa using hmem, hv'⟩, fun e' he' => ?_⟩
        have h := huniq (.inl ⟨j', e'⟩)
          ⟨by simpa using he'.1, (inl_vertex_mem_ends v e').mpr ⟨rfl, he'.2⟩⟩
        simpa using h
      · exact absurd hv (inl_vertex_not_mem_const v c)
    choose y hy using restrict
    refine ⟨y, Finset.ext fun edge => ?_⟩
    rcases edge with ⟨j, e⟩ | c
    · rw [inl_mem_matchingOf, hy j, Finset.mem_filter]
      simp
    · refine iff_of_true ?_ (inr_mem_matchingOf y c)
      obtain ⟨edge, ⟨hmem, hv⟩, -⟩ := hM (Sum.inr (c, 0))
      rw [inr_vertex_mem_ends] at hv
      exact hv ▸ hmem
  · rintro ⟨y, rfl⟩ vertex
    rcases vertex with ⟨j, v⟩ | ⟨c, side⟩
    · have hperf : (G j).graph.IsPerfectMatching (matching j (y j)) :=
        ((valid j).complete _).mpr ⟨y j, rfl⟩
      obtain ⟨e, ⟨hmem, hv⟩, huniq⟩ := hperf v
      refine ⟨.inl ⟨j, e⟩, ⟨(inl_mem_matchingOf y j e).mpr hmem,
        (inl_vertex_mem_ends v e).mpr ⟨rfl, hv⟩⟩, fun edge hedge => ?_⟩
      obtain ⟨hmem', hv'⟩ := hedge
      rcases edge with ⟨j', e'⟩ | c
      · obtain ⟨rfl, hv''⟩ := (inl_vertex_mem_ends v e').mp hv'
        rw [huniq e' ⟨(inl_mem_matchingOf y _ e').mp hmem', hv''⟩]
      · exact absurd hv' (inl_vertex_not_mem_const v c)
    · refine ⟨.inr c, ⟨inr_mem_matchingOf y c, (inr_vertex_mem_ends c side _).mpr rfl⟩,
        fun edge hedge => (inr_vertex_mem_ends c side edge).mp hedge.2⟩

omit [DecidableEq ι] in
lemma matchingOf_injective (valid : ∀ j, (G j).IsValid (matching j)) :
    Function.Injective (matchingOf (W := W) matching) := by
  intro y y' h
  funext j
  refine (valid j).injective (Finset.ext fun e => ?_)
  rw [← inl_mem_matchingOf (W := W) y j e, h, inl_mem_matchingOf]

variable [Monoid Γ]

/-- In the matching of `y`, each position of the word is served by exactly one edge, which
carries the value of the letter there, or by none when that value is `1`. -/
lemma exists_edge_at (valid : ∀ j, (G j).IsValid (matching j))
    (hslot : ∀ j t (occ : ℕ × (Fin (n j) → Γ)), (occurrences W j)[t]? = some occ →
      ∀ k, occ.2 k ≠ 1 → (G j).slot t k ≠ none)
    (y : ∀ j, Fin (n j)) (i : Fin W.length) :
    (∃ edge ∈ matchingOf (W := W) matching y, position G W edge = i.val ∧
      label G W edge = Letter.eval y (W.get i) ∧
      ∀ other ∈ matchingOf (W := W) matching y, position G W other = i.val → other = edge) ∨
    (Letter.eval y (W.get i) = 1 ∧
      ∀ other ∈ matchingOf (W := W) matching y, position G W other ≠ i.val) := by
  cases hW : W.get i with
  | const g =>
    have hc : (W.get i).IsConst := by rw [hW]; trivial
    refine Or.inl ⟨.inr ⟨i, hc⟩, inr_mem_matchingOf _ _, rfl, ?_, fun other hmem hpos => ?_⟩
    · change (W.get i).constValue = _
      rw [hW]; rfl
    · rcases other with ⟨j, e⟩ | c
      · cases h : assigned G W j e with
        | none =>
          simp only [position, h, Option.elim_none] at hpos
          exact absurd hpos i.isLt.ne'
        | some value =>
          obtain ⟨pos, lab⟩ := value
          simp only [position, h, Option.elim_some] at hpos
          obtain ⟨t, ht, k, -, hp, -⟩ := assigned_eq_some h
          have hm : (pos, ((occurrences W j)[t]).2) ∈ occurrences W j := by
            rw [hp]; exact List.getElem_mem ht
          rw [mem_occurrences_iff, hpos, List.getElem?_eq_getElem i.isLt] at hm
          rw [List.get_eq_getElem] at hW
          rw [hW] at hm
          exact absurd (Option.some.inj hm) (by simp)
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext hpos))
  | var j f =>
    have hm : (i.val, f) ∈ occurrences W j := by
      rw [mem_occurrences_iff, List.getElem?_eq_getElem i.isLt, ← List.get_eq_getElem, hW]
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hm
    cases he : (G j).slot t (y j) with
    | none =>
      have hval : f (y j) = 1 := by
        by_contra hne
        exact hslot j t (i.val, f) (by rw [List.getElem?_eq_getElem ht, hget]) (y j) hne he
      refine Or.inr ⟨by simpa [Letter.eval] using hval, fun other hother hpos => ?_⟩
      rcases other with ⟨j', e'⟩ | c
      · cases h : assigned G W j' e' with
        | none =>
          simp only [position, h, Option.elim_none] at hpos
          exact absurd hpos i.isLt.ne'
        | some value =>
          obtain ⟨pos, lab⟩ := value
          simp only [position, h, Option.elim_some] at hpos
          obtain ⟨t', ht', k', hslot', hp, -⟩ := assigned_eq_some h
          have hm' : (pos, ((occurrences W j')[t']).2) ∈ occurrences W j' := by
            rw [hp]; exact List.getElem_mem ht'
          rw [mem_occurrences_iff, hpos, List.getElem?_eq_getElem i.isLt, ← List.get_eq_getElem,
            hW] at hm'
          have hj : j = j' := (Letter.var.inj (Option.some.inj hm')).1
          subst hj
          have hk : k' = y j :=
            (((valid j).slot_private t' k' e' hslot' (y j)).mp
              ((inl_mem_matchingOf y j e').mp hother)).symm
          have htt : t' = t := by
            refine occurrences_index_unique j ht' ht ?_
            rw [← hp, hpos, hget]
          rw [hk, htt, he] at hslot'
          exact absurd hslot' (by simp)
      · have hci : c.1 = i := Fin.ext hpos
        have hc := c.2
        rw [hci, hW] at hc
        exact hc.elim
    | some e =>
    have hass := assigned_of_slot (valid j) ht he
    rw [hget] at hass
    have hmem : e ∈ matching j (y j) := ((valid j).slot_private t (y j) e he (y j)).mpr rfl
    refine Or.inl ⟨.inl ⟨j, e⟩, (inl_mem_matchingOf y j e).mpr hmem, ?_, ?_, fun other hother hpos => ?_⟩
    · simp [position, hass]
    · simp [label, hass, Letter.eval]
    · rcases other with ⟨j', e'⟩ | c
      · cases h : assigned G W j' e' with
        | none =>
          simp only [position, h, Option.elim_none] at hpos
          exact absurd hpos i.isLt.ne'
        | some value =>
          obtain ⟨pos, lab⟩ := value
          simp only [position, h, Option.elim_some] at hpos
          obtain ⟨t', ht', k', hslot', hp, -⟩ := assigned_eq_some h
          have hm' : (pos, ((occurrences W j')[t']).2) ∈ occurrences W j' := by
            rw [hp]; exact List.getElem_mem ht'
          rw [mem_occurrences_iff, hpos, List.getElem?_eq_getElem i.isLt, ← List.get_eq_getElem,
            hW] at hm'
          have hj : j = j' := by
            have := Option.some.inj hm'
            exact (Letter.var.inj this).1
          subst hj
          have hk : k' = y j := by
            have := (inl_mem_matchingOf y j e').mp hother
            exact (((valid j).slot_private t' k' e' hslot' (y j)).mp this).symm
          have htt : t' = t := by
            refine occurrences_index_unique j ht' ht ?_
            rw [← hp, hpos, hget]
          subst hk htt
          rw [he] at hslot'
          rw [Option.some.inj hslot']
      · have hci : c.1 = i := Fin.ext hpos
        have hc := c.2
        rw [hci, hW] at hc
        exact hc.elim

omit [Fintype ι] [Monoid Γ] in
lemma position_le (edge : Edge G W) : position G W edge ≤ W.length := by
  rcases edge with ⟨j, e⟩ | c
  · cases h : assigned G W j e with
    | none => simp [position, h]
    | some value =>
      obtain ⟨pos, lab⟩ := value
      obtain ⟨t, ht, -, -, hp, -⟩ := assigned_eq_some h
      have hm : (pos, ((occurrences W j)[t]).2) ∈ occurrences W j := by
        rw [hp]; exact List.getElem_mem ht
      rw [mem_occurrences_iff] at hm
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hm
      simpa [position, h] using hlt.le
  · exact c.1.isLt.le

omit [Fintype ι] in
lemma label_of_position_eq_length (edge : Edge G W) (h : position G W edge = W.length) :
    label G W edge = 1 := by
  rcases edge with ⟨j, e⟩ | c
  · cases hass : assigned G W j e with
    | none => simp [label, hass]
    | some value =>
      obtain ⟨pos, lab⟩ := value
      simp only [position, hass, Option.elim_some] at h
      obtain ⟨t, ht, -, -, hp, -⟩ := assigned_eq_some hass
      have hm : (pos, ((occurrences W j)[t]).2) ∈ occurrences W j := by
        rw [hp]; exact List.getElem_mem ht
      rw [mem_occurrences_iff] at hm
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hm
      exact absurd h hlt.ne
  · exact absurd h c.1.isLt.ne

/-- The ordered product of the matching of `y` is the value of the word at `y`. -/
lemma ordProd_matchingOf (valid : ∀ j, (G j).IsValid (matching j))
    (hslot : ∀ j t (occ : ℕ × (Fin (n j) → Γ)), (occurrences W j)[t]? = some occ →
      ∀ k, occ.2 k ≠ 1 → (G j).slot t k ≠ none)
    (y : ∀ j, Fin (n j)) :
    letI := edgeOrder G W
    ordProd (label G W) (matchingOf (W := W) matching y) = wordEval W y := by
  let := edgeOrder G W
  classical
  have spec : ∀ i : Fin W.length, ∃ o : Option (Edge G W),
      (∀ edge, o = some edge → edge ∈ matchingOf (W := W) matching y ∧ position G W edge = i.val ∧
        label G W edge = Letter.eval y (W.get i)) ∧
      (o = none → Letter.eval y (W.get i) = 1) ∧
      (∀ other ∈ matchingOf (W := W) matching y, position G W other = i.val → o = some other) := by
    intro i
    rcases exists_edge_at valid hslot y i with ⟨edge, hm, hp, hl, hu⟩ | ⟨h1, hno⟩
    · refine ⟨some edge, fun e he => ?_, fun h => (Option.some_ne_none _ h).elim,
        fun other ho hpo => by rw [hu other ho hpo]⟩
      obtain rfl := Option.some.inj he
      exact ⟨hm, hp, hl⟩
    · exact ⟨none, fun e he => (Option.some_ne_none _ he.symm).elim, fun _ => h1,
        fun other ho hpo => absurd hpo (hno other ho)⟩
  choose serve hsome hnone huniq using spec
  have lt_of_position : ∀ a b : Edge G W, position G W a < position G W b → a < b := by
    intro a b h
    change toLex (position G W a, Fintype.equivFin (Edge G W) a)
      < toLex (position G W b, Fintype.equivFin (Edge G W) b)
    exact Prod.Lex.left _ _ h
  set head : List (Edge G W) := (List.finRange W.length).filterMap serve with hhead
  set tail : List (Edge G W) :=
    ((matchingOf (W := W) matching y).filter fun edge => position G W edge = W.length).sort (· ≤ ·)
    with htail
  have mem_tail : ∀ edge, edge ∈ tail ↔
      edge ∈ matchingOf (W := W) matching y ∧ position G W edge = W.length := by
    intro edge
    rw [htail, Finset.mem_sort, Finset.mem_filter]
  have head_lt : head.Pairwise (· < ·) := by
    rw [hhead]
    refine (List.pairwise_lt_finRange W.length).filterMap serve fun a b hab x hx z hz => ?_
    exact lt_of_position _ _ (by rw [(hsome a x hx).2.1, (hsome b z hz).2.1]; exact hab)
  have cross : ∀ a ∈ head, ∀ b ∈ tail, a < b := by
    intro a ha b hb
    rw [hhead, List.mem_filterMap] at ha
    obtain ⟨i, -, hi⟩ := ha
    exact lt_of_position _ _ (by rw [(hsome i a hi).2.1, ((mem_tail b).mp hb).2]; exact i.isLt)
  have sorted : (head ++ tail).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    exact ⟨head_lt.imp le_of_lt, by rw [htail]; exact Finset.pairwise_sort _ _,
      fun a ha b hb => (cross a ha b hb).le⟩
  have nodup : (head ++ tail).Nodup := by
    rw [List.nodup_append]
    exact ⟨head_lt.imp ne_of_lt, by rw [htail]; exact Finset.sort_nodup _ _,
      fun a ha b hb => (cross a ha b hb).ne⟩
  have hset : (head ++ tail).toFinset = matchingOf (W := W) matching y := by
    ext edge
    rw [List.mem_toFinset, List.mem_append, mem_tail, hhead, List.mem_filterMap]
    constructor
    · rintro (⟨i, -, hi⟩ | h)
      · exact (hsome i edge hi).1
      · exact h.1
    · intro h
      rcases (position_le edge).lt_or_eq with hlt | heq
      · exact Or.inl ⟨⟨_, hlt⟩, List.mem_finRange _, huniq ⟨_, hlt⟩ edge h rfl⟩
      · exact Or.inr ⟨h, heq⟩
  have hsort : (matchingOf (W := W) matching y).sort (· ≤ ·) = head ++ tail := by
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) nodup).mpr sorted
  have htailprod : (tail.map (label G W)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hx
    exact label_of_position_eq_length edge ((mem_tail edge).mp hedge).2
  have hheadprod : (head.map (label G W)).prod = (W.map (Letter.eval y)).prod := by
    have along : ∀ L : List (Fin W.length), ((L.filterMap serve).map (label G W)).prod
        = (L.map fun i => Letter.eval y (W.get i)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        cases h : serve a with
        | none => rw [List.filterMap_cons, h, List.map_cons, List.prod_cons, hnone a h, one_mul, ih]
        | some edge =>
          rw [List.filterMap_cons, h, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            (hsome a edge h).2.2, ih]
    have letters : ((List.finRange W.length).map fun i => Letter.eval y (W.get i))
        = W.map (Letter.eval y) := List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hhead, along, letters]
  unfold ordProd wordEval
  rw [hsort, List.map_append, List.prod_append, htailprod, mul_one, hheadprod]

/-- **Word compilation**: the number of perfect matchings of the built graph with ordered product
`g` is the number of assignments under which the word has the value `g`. -/
theorem matchCount_eq_wordCount (valid : ∀ j, (G j).IsValid (matching j))
    (hslot : ∀ j t (occ : ℕ × (Fin (n j) → Γ)), (occurrences W j)[t]? = some occ →
      ∀ k, occ.2 k ≠ 1 → (G j).slot t k ≠ none) (g : Γ) :
    letI := edgeOrder G W
    matchCount (Compile.graph G W) (label G W) g = wordCount W g := by
  let := edgeOrder G W
  classical
  unfold matchCount wordCount
  symm
  refine Finset.card_bij (fun y _ => matchingOf (W := W) matching y) (fun y hy => ?_)
    (fun a _ b _ h => matchingOf_injective valid h) (fun M hM => ?_)
  · rw [Finset.mem_filter] at hy ⊢
    refine ⟨?_, by rw [ordProd_matchingOf valid hslot]; exact hy.2⟩
    unfold OEGraph.perfectMatchings
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (isPerfectMatching_iff valid _).mpr ⟨y, rfl⟩⟩
  · rw [Finset.mem_filter] at hM
    obtain ⟨hperf, hprod⟩ := hM
    unfold OEGraph.perfectMatchings at hperf
    rw [Finset.mem_filter] at hperf
    obtain ⟨y, rfl⟩ := (isPerfectMatching_iff valid _).mp hperf.2
    rw [ordProd_matchingOf valid hslot] at hprod
    exact ⟨y, by simpa using hprod, rfl⟩

end Compile

end GroupMatching

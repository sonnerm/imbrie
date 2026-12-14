import imbrie.I1MSupp

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ} {X : State L} {i : X.ord.idx} {j k : X.aIdx}

private theorem mem_admissible_base {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι]
    (F : PV.Frame n σ ι) (conn : Finset ι) :
    ShellIx.base ∈ ShellIx.admissible F conn := by
  unfold ShellIx.admissible
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))))

private theorem mem_admissible_oneL {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι]
    (F : PV.Frame n σ ι) (conn : Finset ι) {l : ℕ} {j : ι}
    (hl : l < F.p) (hj : j ∈ conn) {u : Fin n} (hu : u ∈ (F.atom j).sup)
    (he : u.val + l + 1 = F.p) :
    ShellIx.oneL l j ∈ ShellIx.admissible F conn := by
  unfold ShellIx.admissible
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l, j), ?_, rfl⟩)))))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl, hj⟩, u, hu, he⟩

private theorem mem_admissible_oneR {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι]
    (F : PV.Frame n σ ι) (conn : Finset ι) {r : ℕ} {j : ι}
    (hr : r < n - 1 - F.q) (hj : j ∈ conn) {u : Fin n} (hu : u ∈ (F.atom j).sup)
    (he : u.val = F.q + r + 1) :
    ShellIx.oneR r j ∈ ShellIx.admissible F conn := by
  unfold ShellIx.admissible
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, j), ?_, rfl⟩))))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, hj⟩, u, hu, he⟩

private theorem mem_admissible_mixBC {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι]
    (F : PV.Frame n σ ι) (conn : Finset ι) {l r : ℕ} {k j : ι}
    (hl : l < F.p) (hr : r < n - 1 - F.q) (hk : k ∈ conn) (hj : j ∈ conn)
    {u v : Fin n} (hu : u ∈ (F.atom j).sup) (hv : v ∈ (F.atom k).sup)
    (he : u.val + l + 1 = F.p) (hf : v.val = F.q + r + 1) :
    ShellIx.mixBC l r k j ∈ ShellIx.admissible F conn := by
  unfold ShellIx.admissible
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l, r, k, j), ?_, rfl⟩))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_product.mpr ⟨hk, hj⟩⟩⟩,
    ⟨v, hv, hf⟩, ⟨u, hu, he⟩⟩

/-- Cost of the connectors, with the reset of the principal removed. -/
def shellCost (X : State L) (a : ShellIx X.aIdx) : ℕ :=
  (a.conns.map fun j => (X.atom j).grade).sum

/-- A shell with precisely the requested booking and at most the
prescribed total grade of connectors. -/
def ShellCover (X : State L) (i : X.ord.idx) (U : Finset (Fin X.part.n)) (d : ℕ) : Prop :=
  ∃ a ∈ Weak.shells X i, Weak.tBook X i a = U ∧ shellCost X a ≤ d

theorem cover_mono {U : Finset (Fin X.part.n)} {d f : ℕ}
    (h : ShellCover X i U d) (hdf : d ≤ f) : ShellCover X i U f := by
  obtain ⟨a,ha,he,hc⟩ := h
  exact ⟨a,ha,he,hc.trans hdf⟩

theorem cover_base (X : State L) (i : X.ord.idx) (d : ℕ) :
    ShellCover X i (X.ord.entry i).book d := by
  refine ⟨.base, mem_admissible_base _ _, ?_, Nat.zero_le _⟩
  simp only [Weak.tBook, ShellIx.conns, List.map_nil, List.foldr_nil, Finset.union_empty]

/-- A cell missing from the interval of the principal must be on
one of its two sides. -/
theorem outside_principal (hb : X.part.IsBooking (X.ord.entry i).book)
    {u : Fin X.part.n} (hu : u ∉ (X.ord.entry i).book) :
    u.val < (Weak.frame X i).p ∨ (Weak.frame X i).q < u.val := by
  by_contra! h
  apply hu
  rw [← X.pvFrame_P hb]
  exact (PV.Frame.mem_P (Weak.frame X i) (i := u)).mpr h

theorem shell_left (hj : j ∈ Weak.conn X i) {u : Fin X.part.n} (hu : u ∈ (X.atom j).book)
    (he : u.val < (Weak.frame X i).p) :
    ShellIx.oneL ((Weak.frame X i).p - 1 - u.val) j ∈ Weak.shells X i :=
  mem_admissible_oneL (Weak.frame X i) (Weak.conn X i) (by omega) hj hu (by omega)

theorem shell_right (hj : j ∈ Weak.conn X i) {u : Fin X.part.n} (hu : u ∈ (X.atom j).book)
    (he : (Weak.frame X i).q < u.val) :
    ShellIx.oneR (u.val - 1 - (Weak.frame X i).q) j ∈ Weak.shells X i :=
  mem_admissible_oneR (Weak.frame X i) (Weak.conn X i) (by omega) hj hu (by omega)

/-- Connector labels may be rearranged after rebooking. When two
different ends survive, use one mixed shell. -/
theorem shell_both (hj : j ∈ Weak.conn X i) (hk : k ∈ Weak.conn X i)
    {u v : Fin X.part.n} (hu : u ∈ (X.atom j).book) (hv : v ∈ (X.atom k).book)
    (he : u.val < (Weak.frame X i).p) (hf : (Weak.frame X i).q < v.val) :
    ShellIx.mixBC ((Weak.frame X i).p - 1 - u.val) (v.val - 1 - (Weak.frame X i).q) k j ∈
      Weak.shells X i :=
  mem_admissible_mixBC (Weak.frame X i) (Weak.conn X i) (by omega) (by omega) hk hj hu hv
    (by omega) (by omega)


theorem inside_principal (hb : X.part.IsBooking (X.ord.entry i).book)
    {u : Fin X.part.n} (hu : u ∈ (X.ord.entry i).book) :
    (Weak.frame X i).p ≤ u.val ∧ u.val ≤ (Weak.frame X i).q := by
  rw [← X.pvFrame_P hb] at hu
  exact (PV.Frame.mem_P (Weak.frame X i) (i := u)).mp hu

/-- A repeated or redundant connector can be dropped. Otherwise its
full booking is available from either one-end term. -/
theorem cover_one (hb : X.part.IsBooking (X.ord.entry i).book) (hj : j ∈ Weak.conn X i) :
    ShellCover X i ((X.ord.entry i).book ∪ (X.atom j).book) (X.atom j).grade := by
  by_cases h : (X.atom j).book ⊆ (X.ord.entry i).book
  · rw [Finset.union_eq_left.mpr h]
    exact cover_base X i _
  obtain ⟨u,hu,hn⟩ := Finset.not_subset.mp h
  rcases outside_principal hb hn with h | h
  · exact ⟨_,shell_left hj hu h, by simp [Weak.tBook, ShellIx.conns],
      by simp [shellCost, ShellIx.conns]⟩
  · exact ⟨_,shell_right hj hu h, by simp [Weak.tBook, ShellIx.conns],
      by simp [shellCost, ShellIx.conns]⟩

/-- When each connector adds a cell missed by both the principal and
the other connector, the two new cells must be on opposite sides. -/
theorem cover_split (hb : X.part.IsBooking (X.ord.entry i).book) (hiv : I1MSupp.PosIval X)
    (hj : j ∈ Weak.conn X i) (hk : k ∈ Weak.conn X i)
    {u v : Fin X.part.n} (hu : u ∈ (X.atom j).book) (hv : v ∈ (X.atom k).book)
    (hnu : u ∉ (X.ord.entry i).book ∪ (X.atom k).book)
    (hnv : v ∉ (X.ord.entry i).book ∪ (X.atom j).book)
    (huv : u ≤ v) :
    ShellCover X i ((X.ord.entry i).book ∪ ((X.atom j).book ∪ (X.atom k).book))
      ((X.atom j).grade + (X.atom k).grade) := by
  obtain ⟨pj,w,hw⟩ := I1MSupp.conn_meets hb hj
  obtain ⟨pk,y,hy⟩ := I1MSupp.conn_meets hb hk
  obtain ⟨hw,hw'⟩ := Finset.mem_inter.mp hw
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  have hw₀ := (inside_principal hb hw').1
  have hy₁ := (inside_principal hb hy').2
  have hl : u.val < (Weak.frame X i).p := by
    refine (outside_principal hb (fun h => hnu (Finset.mem_union_left _ h))).resolve_right ?_
    intro h
    exact hnu (Finset.mem_union_right _ (hiv k pk y v u hy hv (by omega) huv))
  have hr : (Weak.frame X i).q < v.val := by
    refine (outside_principal hb (fun h => hnv (Finset.mem_union_left _ h))).resolve_left ?_
    intro h
    exact hnv (Finset.mem_union_right _ (hiv j pj u w v hu hw huv (by omega)))
  refine ⟨_,shell_both hj hk hu hv hl hr, ?_, ?_⟩
  · simp [Weak.tBook, ShellIx.conns, Finset.union_comm]
  · simp [shellCost, ShellIx.conns, Nat.add_comm]

theorem cover_pair (hb : X.part.IsBooking (X.ord.entry i).book) (hiv : I1MSupp.PosIval X)
    (hj : j ∈ Weak.conn X i) (hk : k ∈ Weak.conn X i) :
    ShellCover X i ((X.ord.entry i).book ∪ ((X.atom j).book ∪ (X.atom k).book))
      ((X.atom j).grade + (X.atom k).grade) := by
  by_cases hk' : (X.atom k).book ⊆ (X.ord.entry i).book ∪ (X.atom j).book
  · rw [← Finset.union_assoc, Finset.union_eq_left.mpr hk']
    exact cover_mono (cover_one hb hj) (Nat.le_add_right _ _)
  by_cases hj' : (X.atom j).book ⊆ (X.ord.entry i).book ∪ (X.atom k).book
  · rw [Finset.union_comm (X.atom j).book, ← Finset.union_assoc, Finset.union_eq_left.mpr hj']
    exact cover_mono (cover_one hb hk) (Nat.le_add_left _ _)
  obtain ⟨u,hu,hnu⟩ := Finset.not_subset.mp hj'
  obtain ⟨v,hv,hnv⟩ := Finset.not_subset.mp hk'
  rcases le_total u v with h | h
  · exact cover_split hb hiv hj hk hu hv hnu hnv h
  · rw [Finset.union_comm (X.atom j).book, Nat.add_comm]
    exact cover_split hb hiv hk hj hv hu hnv hnu h


/-- A covered connector either adds no new cells or has a connector
on exactly those cells at no larger grade. -/
def ConnectorCover (X : State L) (i : X.ord.idx) (U : Finset (Fin X.part.n)) (d : ℕ) : Prop :=
  U ⊆ (X.ord.entry i).book ∨
    ∃ j ∈ Weak.conn X i, (X.atom j).book = U ∧ (X.atom j).grade ≤ d

theorem cover_single_match (hb : X.part.IsBooking (X.ord.entry i).book)
    {U : Finset (Fin X.part.n)} {d : ℕ} (h : ConnectorCover X i U d) :
    ShellCover X i ((X.ord.entry i).book ∪ U) d := by
  rcases h with h | ⟨j,hj,rfl,hg⟩
  · rw [Finset.union_eq_left.mpr h]; exact cover_base X i _
  · exact cover_mono (cover_one hb hj) hg

theorem cover_double_match (hb : X.part.IsBooking (X.ord.entry i).book) (hiv : I1MSupp.PosIval X)
    {U V : Finset (Fin X.part.n)} {d e : ℕ} (h : ConnectorCover X i U d) (h' : ConnectorCover X i V e) :
    ShellCover X i ((X.ord.entry i).book ∪ (U ∪ V)) (d + e) := by
  rcases h with h | ⟨j,hj,rfl,hg⟩
  · rw [← Finset.union_assoc, Finset.union_eq_left.mpr h]
    exact cover_mono (cover_single_match hb h') (Nat.le_add_left _ _)
  rcases h' with h' | ⟨k,hk,rfl,hg'⟩
  · rw [Finset.union_comm (X.atom j).book, ← Finset.union_assoc, Finset.union_eq_left.mpr h']
    exact cover_mono (cover_one hb hj) (hg.trans (Nat.le_add_right _ _))
  exact cover_mono (cover_pair hb hiv hj hk) (Nat.add_le_add hg hg')

theorem union_rebook (A B : Partition L) (U V : Finset (Fin A.n)) :
    A.rebook B (U ∪ V) = A.rebook B U ∪ A.rebook B V := by
  ext c
  simp [Partition.rebook, Partition.meeting, Partition.phys_union, Finset.inter_union_distrib_left,
    Finset.union_nonempty]

/-- Any local shell can be reconstructed on the witness, retaining
the full booking while dropping connectors made redundant by coarsening. -/
theorem transferred_shell {Y : State L} {k : Y.ord.idx}
    (hb : Y.part.IsBooking (Y.ord.entry k).book) (hiv : I1MSupp.PosIval Y)
    (he : (Y.ord.entry k).book = X.part.rebook Y.part (X.ord.entry i).book)
    (a : ShellIx X.aIdx)
    (hc : ∀ z ∈ a.conns, ConnectorCover Y k (X.part.rebook Y.part (X.atom z).book) (X.atom z).grade) :
    ShellCover Y k (X.part.rebook Y.part (Weak.tBook X i a)) (shellCost X a) := by
  cases a with
  | base =>
    simp only [Weak.tBook, ShellIx.conns, List.map_nil, List.foldr_nil, Finset.union_empty, ← he]
    exact cover_base Y k _
  | oneL _ z | oneR _ z | mixD _ _ z =>
    simp only [Weak.tBook, ShellIx.conns, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Finset.union_empty, union_rebook, ← he, shellCost, List.sum_cons, List.sum_nil, add_zero]
    exact cover_single_match hb (hc z (by simp [ShellIx.conns]))
  | mixBC _ _ z w | mixBE _ _ z w =>
    simp only [Weak.tBook, ShellIx.conns, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Finset.union_empty, union_rebook, ← he, shellCost, List.sum_cons, List.sum_nil, add_zero]
    exact cover_double_match hb hiv (hc z (by simp [ShellIx.conns])) (hc w (by simp [ShellIx.conns]))

end QATests

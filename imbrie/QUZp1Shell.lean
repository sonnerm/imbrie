import imbrie.QUZfSplit

/-! # QUZp1Shell · C3 of `QU_PLAN_COLLAR.md` §4 C: the shells of a record that is not exact (union form)

Block `QUZp1` of D2; log `imbrie/QU_ZP1_log.md`.

The plan's question (§8 Q1): what is the support of a shell `A_t` of a principal whose operator is only
known to act on its booking PLUS a set of sites outside the zone? Answer, read off the PV definitions
(`PVTelescope`, `PXShellTransfer`): the **union form** holds.

* A PV shell is an entrywise scalar multiple `ofScalar s (lift g^off)` (`ShellIx.pv_eq_ofScalar`). Its
  scalar `s` reads the configurations only on the window of the shell (`Frame.Δ_splice`,
  `gap_splice`: labels off the window are replaced by `plus` through `ev`), and the atoms enter only
  through `Transfer.atomOf`, which reads an atom through the cells of its BOOKING (`PV.splice d.book`),
  never through its operator's support. So the support facts of the atoms play no role.
* On a nonzero entry, the scalar of a shell indexed by connectors forces each connector to read the
  new corner cell(s) of the window (`eI_corner`, `bI_corner`, `dI_corner`: `Frame.Δ_left_eq`,
  `Δ_right_eq`, no locality of `W` used). Every connector of an admissible shell is a positive atom
  meeting the principal (`I1MSupp.conns_mem`, `conn_meets`), with an interval booking; so the window is
  covered by the shell booking (`Frame.cover_left`, `cover_right`, `cover_both`, `cover`).
* Hence (`pv_local_union`): if `W` is local on `P ∪ K` (any set `K` of cells), every admissible shell of
  `W` is local on `Σ_t ∪ K`; for `K = ∅` this is upstream's `PX.shell_local`.

Results: `P1.pv_local_union` (PV level), `QUZ.A_suppU` (the rule's shell `Weak.A`), `QUZ.shellS_suppU`
(the completed shell, `I1WPrim.shellS`), and in zone form `QUZ.shellS_suppZ` (support on the shell
booking plus the complement of the cellular interior `cellInt Z X`), `QUZ.cellInt_compl_eq` (that
complement is a union of cells). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW

namespace P1

section PVLevel
variable {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι)

/-- The window read by the scalar of a shell. -/
def winOf : ShellIx ι → Finset (Fin n)
  | .base => F.win 0 0
  | .oneL l _ => F.win (l + 1) 0
  | .oneR r _ => F.win 0 (r + 1)
  | .mixD l r _ => F.win (l + 1) (r + 1)
  | .mixBC l r _ _ => F.win (l + 1) (r + 1)
  | .mixBE l r _ _ => F.win (l + 1) (r + 1)

theorem P_sub_winOf (t : ShellIx ι) : F.P ⊆ winOf F t := by
  cases t <;> exact F.P_sub _ _

/-- **A shell is local on every set containing its window, on which `W` is local.** -/
theorem pv_local_of_win {T : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local T W) (f : ℝ → ℝ)
    (t : ShellIx ι) (ht : winOf F t ⊆ T) : PV.Local T (t.pv F f W) := by
  cases t with
  | base =>
    exact hW.scalar _ fun u v w _ => by simp only [F.gap_splice ht]
  | oneL l j =>
    have h₀ : F.win l 0 ⊆ T := (F.win_mono (by omega) le_rfl).trans ht
    exact hW.scalar _ fun u v w _ => by
      simp only [PV.Frame.eI, F.Δ_splice h₀, F.Δ_splice ht, F.gap_splice h₀, F.gap_splice ht]
  | oneR r j =>
    have h₀ : F.win 0 r ⊆ T := (F.win_mono le_rfl (by omega)).trans ht
    exact hW.scalar _ fun u v w _ => by
      simp only [PV.Frame.bI, F.Δ_splice h₀, F.Δ_splice ht, F.gap_splice h₀, F.gap_splice ht]
  | mixD l r j =>
    have h₁ : F.win l r ⊆ T := (F.win_mono (by omega) (by omega)).trans ht
    have h₂ : F.win (l + 1) r ⊆ T := (F.win_mono le_rfl (by omega)).trans ht
    have h₃ : F.win l (r + 1) ⊆ T := (F.win_mono (by omega) le_rfl).trans ht
    exact hW.scalar _ fun u v w _ => by
      simp only [PV.Frame.dI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃, F.Δ_splice ht,
        F.gap_splice h₂, F.gap_splice ht]
  | mixBC l r j k =>
    have h₁ : F.win l r ⊆ T := (F.win_mono (by omega) (by omega)).trans ht
    have h₃ : F.win l (r + 1) ⊆ T := (F.win_mono (by omega) le_rfl).trans ht
    exact hW.scalar _ fun u v w _ => by
      simp only [PV.Frame.bI, PV.Frame.cI, PV.Frame.eI, F.Δ_splice h₁, F.Δ_splice h₃, F.Δ_splice ht,
        F.gap_splice h₁, F.gap_splice h₃, F.gap_splice ht]
  | mixBE l r j k =>
    have h₁ : F.win l r ⊆ T := (F.win_mono (by omega) (by omega)).trans ht
    have h₂ : F.win (l + 1) r ⊆ T := (F.win_mono le_rfl (by omega)).trans ht
    have h₃ : F.win l (r + 1) ⊆ T := (F.win_mono (by omega) le_rfl).trans ht
    exact hW.scalar _ fun u v w _ => by
      simp only [PV.Frame.bI, PV.Frame.eI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃,
        F.gap_splice h₁, F.gap_splice h₂, F.gap_splice ht]

/-- A nonzero left increment reads the new left cell (no locality of `W` used). -/
theorem eI_corner {j : ι} {l r : ℕ} {u v : PV.Cfg n σ} (h : F.eI j l r u v ≠ 0) :
    ∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p := by
  by_contra hn
  push Not at hn
  exact h (by rw [PV.Frame.eI, F.Δ_left_eq hn, sub_self])

/-- A nonzero right increment reads the new right cell. -/
theorem bI_corner {j : ι} {l r : ℕ} {u v : PV.Cfg n σ} (h : F.bI j l r u v ≠ 0) :
    ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1 := by
  by_contra hn
  push Not at hn
  exact h (by rw [PV.Frame.bI, F.Δ_right_eq hn, sub_self])

/-- A nonzero mixed increment reads both new cells. -/
theorem dI_corner {j : ι} {l r : ℕ} {u v : PV.Cfg n σ} (h : F.dI j l r u v ≠ 0) :
    (∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) ∧ ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    push Not at hn
    exact h (by rw [PV.Frame.dI, F.Δ_left_eq hn, F.Δ_left_eq hn]; ring)
  · by_contra hn
    push Not at hn
    exact h (by rw [PV.Frame.dI, F.Δ_right_eq hn, F.Δ_right_eq hn]; ring)

omit [Fintype ι] in
/-- The cells of the connectors of a shell. -/
def connSup (t : ShellIx ι) : Finset (Fin n) := (t.conns.map fun j => (F.atom j).sup).foldr (· ∪ ·) ∅

omit [Fintype ι] in
theorem sup_sub_connSup {t : ShellIx ι} {j : ι} (hj : j ∈ t.conns) : (F.atom j).sup ⊆ connSup F t :=
  fun x hx => (I1MSupp.mem_foldr_union (fun j => (F.atom j).sup) x t.conns).2 ⟨j, hj, hx⟩

/-- **The union form at the PV level**: if `W` is local on the principal plus a set `K` of cells, a
shell indexed by connectors with interval supports meeting the principal is local on the principal,
the connectors' supports and `K`. -/
theorem pv_local_union {K : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local (F.P ∪ K) W) (f : ℝ → ℝ)
    (t : ShellIx ι)
    (hc : ∀ j ∈ t.conns, PV.IsIval (F.atom j).sup ∧ ∃ b ∈ (F.atom j).sup, b ∈ F.P) :
    PV.Local (F.P ∪ connSup F t ∪ K) (t.pv F f W) := by
  have hT : PV.Local (winOf F t ∪ K) (t.pv F f W) :=
    pv_local_of_win F (hW.mono (union_subset_union (P_sub_winOf F t) subset_rfl)) f t subset_union_left
  refine hT.of_nonzero fun u v hne => union_subset ?_ subset_union_right
  refine Finset.Subset.trans ?_ subset_union_left
  have hP : ∀ b ∈ F.P, F.p ≤ b.val ∧ b.val ≤ F.q := fun b hb => F.mem_P.mp hb
  cases t with
  | base => exact subset_union_left
  | oneL l j =>
    simp only [ShellIx.pv, PV.Frame.oneL] at hne
    obtain ⟨hs, -⟩ := PV.ofScalar_ne hne
    have he : F.eI j l 0 u v ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨hI, hm⟩ := hc j (by simp [ShellIx.conns])
    exact (F.cover_left hI (eI_corner F he) hm).trans
      (union_subset_union subset_rfl (sup_sub_connSup F (by simp [ShellIx.conns])))
  | oneR r j =>
    simp only [ShellIx.pv, PV.Frame.oneR] at hne
    obtain ⟨hs, -⟩ := PV.ofScalar_ne hne
    have he : F.bI j 0 r u v ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨hI, hm⟩ := hc j (by simp [ShellIx.conns])
    exact (F.cover_right hI (bI_corner F he) hm).trans
      (union_subset_union subset_rfl (sup_sub_connSup F (by simp [ShellIx.conns])))
  | mixD l r j =>
    simp only [ShellIx.pv, PV.Frame.mixD] at hne
    obtain ⟨hs, -⟩ := PV.ofScalar_ne hne
    have he : F.dI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨hI, -⟩ := hc j (by simp [ShellIx.conns])
    obtain ⟨h1, h2⟩ := dI_corner F he
    exact (F.cover_both hI h1 h2).trans
      ((sup_sub_connSup F (by simp [ShellIx.conns])).trans subset_union_right)
  | mixBC l r j k =>
    simp only [ShellIx.pv, PV.Frame.mixBC] at hne
    obtain ⟨hs, -⟩ := PV.ofScalar_ne hne
    have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
    have he : F.cI k l r u v ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨hIj, b, hb', hbP⟩ := hc j (by simp [ShellIx.conns])
    obtain ⟨hIk, b', hb'', hbP'⟩ := hc k (by simp [ShellIx.conns])
    have hcov := F.cover hIk hIj (eI_corner F he) ⟨b', hb'', (hP b' hbP').1⟩ (bI_corner F hb)
      ⟨b, hb', (hP b hbP).2⟩
    refine hcov.trans (union_subset (union_subset subset_union_left ?_) ?_)
    · exact (sup_sub_connSup F (by simp [ShellIx.conns])).trans subset_union_right
    · exact (sup_sub_connSup F (by simp [ShellIx.conns])).trans subset_union_right
  | mixBE l r j k =>
    simp only [ShellIx.pv, PV.Frame.mixBE] at hne
    obtain ⟨hs, -⟩ := PV.ofScalar_ne hne
    have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
    have he : F.eI k l r u v ≠ 0 := fun h0 => hs (by simp [h0])
    obtain ⟨hIj, b, hb', hbP⟩ := hc j (by simp [ShellIx.conns])
    obtain ⟨hIk, b', hb'', hbP'⟩ := hc k (by simp [ShellIx.conns])
    have hcov := F.cover hIk hIj (eI_corner F he) ⟨b', hb'', (hP b' hbP').1⟩ (bI_corner F hb)
      ⟨b, hb', (hP b hbP).2⟩
    refine hcov.trans (union_subset (union_subset subset_union_left ?_) ?_)
    · exact (sup_sub_connSup F (by simp [ShellIx.conns])).trans subset_union_right
    · exact (sup_sub_connSup F (by simp [ShellIx.conns])).trans subset_union_right

end PVLevel

variable {L : ℕ}

/-- `g^off` keeps any support of the record (the generic form of `I1MSupp.goff_supp'`). -/
theorem goff_suppS {X : State L} {i : X.ord.idx} {S : Finset (Fin L)}
    (hF : MFI.SupportedOn S (X.ord.entry i).op) : MFI.SupportedOn S (Weak.goff X i) := by
  have hd := CrowdedRun.diagonal_supported hF
  intro j hj Q
  exact (hF j hj Q).sub_right (hd j hj Q)

end P1

variable {L : ℕ}

/-- **C3 for the rule's shell (union form)**: if the principal acts on its booking plus the cells `K`,
every admissible shell acts on its shell booking plus `K`. No support fact of any atom is used. -/
theorem A_suppU (P : Params) {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) {K : Finset (Fin X.part.n)}
    (hF : MFI.SupportedOn (X.part.phys ((X.ord.entry i).book ∪ K)) (X.ord.entry i).op) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t ∪ K)) (Weak.A P X i t) := by
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  have hW : PV.Local ((Weak.frame X i).P ∪ K) (Transfer.lift X.part (Weak.goff X i)) := by
    rw [hPb]
    exact Transfer.lift_local _ (P1.goff_suppS hF)
  have hc' : ∀ j ∈ t.conns, PV.IsIval ((Weak.frame X i).atom j).sup ∧
      ∃ b ∈ ((Weak.frame X i).atom j).sup, b ∈ (Weak.frame X i).P := by
    intro j hj
    obtain ⟨-, b, hb⟩ := I1MSupp.conn_meets hbk (PX.conns_mem ht hj)
    refine ⟨hc j hj, b, (mem_inter.mp hb).1, ?_⟩
    rw [hPb]
    exact (mem_inter.mp hb).2
  have hL := P1.pv_local_union (Weak.frame X i) hW (Weak.fd P X i) t hc'
  rw [hPb] at hL
  exact PX.antisym_supp (Transfer.pull_supported _ hL)

/-- **C3 for the completed shell `shellS` (union form)**, every list of units. -/
theorem shellS_suppU (P : Params) (cs : I1WPrim.Units L) {X : State L} {i : X.ord.idx}
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) {K : Finset (Fin X.part.n)}
    (hF : MFI.SupportedOn (X.part.phys ((X.ord.entry i).book ∪ K)) (X.ord.entry i).op) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t ∪ K)) (I1WPrim.shellS P cs X i t) := by
  unfold I1WPrim.shellS
  refine IntervalAverage.SupportedOn.sum' _ fun y _ => WeakB.supp_smul _ ?_
  exact A_suppU P (X := { X with plus := y }) (i := i) ht hbk hc hF

/-- The cells not inside `Z`. -/
def cellsOut (Z : Finset (Fin L)) (X : State L) : Finset (Fin X.part.n) :=
  univ.filter fun c => ¬ X.part.cell c ⊆ Z

/-- **The complement of the cellular interior is a union of cells**: the cells not inside `Z`. -/
theorem cellInt_compl_eq (Z : Finset (Fin L)) (X : State L) :
    (cellInt Z X)ᶜ = X.part.phys (cellsOut Z X) := by
  ext y
  rw [Finset.mem_compl, F.mem_cellInt, X.part.mem_phys, cellsOut, Finset.mem_filter]
  simp

/-- **C3 in zone form**: a principal acting on its booking plus the sites off the cellular interior of
the zone has its admissible completed shells acting on their shell bookings plus those sites. -/
theorem shellS_suppZ (P : Params) (cs : I1WPrim.Units L) {X : State L} {i : X.ord.idx}
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) {Z : Finset (Fin L)}
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book ∪ (cellInt Z X)ᶜ) (X.ord.entry i).op) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t) ∪ (cellInt Z X)ᶜ) (I1WPrim.shellS P cs X i t) := by
  rw [cellInt_compl_eq, ← X.part.phys_union] at hF ⊢
  exact shellS_suppU P cs ht hbk hc hF

end QUZ

import imbrie.I1QNat
import imbrie.I1MSupp
import imbrie.PVTelescope

/-! # QUZpShell · the support of a shell whose principal is NOT exact: the union form (worker QUZ, block Z2)

Round of 2026-12-08 00:25. Plan: `imbrie/QU_PLAN_COLLAR.md` C3 / §8 Q1. Log: `imbrie/QU_Z_log.md`.

`I1MSupp.A_supp` (the shell `Weak.A P X i t` acts on the cells of `tBook`) asks the principal's operator
EXACTLY on its booking: it goes through `PXShellB.shell_local`, whose hypothesis is that the lifted
`g^off` is `PV.Local` on the frame's principal `P`. In the zone route a record whose booking is not inside
the zone is only supported on its booking plus the outside of the zone. This file settles what its shells
do (Q1 of the plan): **the union form is TRUE for every admissible shell**, at the level of CELLS.

Reason, on the definitions (`PVTelescope`): every shell is an entrywise product `ofScalar s W` of the
lifted `g^off` with a real kernel `s u v` built from the reset gaps `F.gap l r u v = Σ_j Δ_j`, and
`Δ_j l r` reads the labels of the cells of the WINDOW `F.win l r` only (the other labels are evaluated at
the plus label: `F.ev`). So a shell is local on any set of cells that contains the support of `W` and its
largest window (`phi_union`, `oneL_union`, …: `PV.Local.scalar`, no hypothesis on `W` beyond locality
somewhere). For an ADMISSIBLE index the window lies in the principal and the connectors' bookings by
metadata alone (`I1QNat.mem_admissible`: a connector of depth `l` reads the new cell `p − l − 1` and meets
`P`; `PV.Frame.cover_left/right/both/cover`), where upstream gets this from the nonvanishing of the
increment at an exact `W`. Hence:

* **`shell_union`** (cells): `W` local on `S` ⟹ `t.pv F f W` local on `S ∪ P ∪ (connectors' supports)`;
* **`A_suppU`**: `Weak.goff X i` supported on the cells `K` ⟹ `Weak.A P X i t` supported on the cells
  `K ∪ tBook X i t`, for `t ∈ Weak.shells X i`;
* **`shellS_suppU`**: the same for the completed shell `I1WPrim.shellS`.

Caveat (what "at the level of cells" costs): the statement is about sets of the form `P.phys K`. A support
`phys (book) ∪ Zᶜ` is of that form only when `Zᶜ` is a union of cells, i.e. when the zone is
cell-saturated. For a general zone one first shrinks it to the union of the cells inside it (at most one
stored cell lost on each side: `≤ 216·a_k` sites, inside the reach margin of the box families). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZp

open ImbrieModel PX

/-! ## 1. Cells: every shell kernel reads its largest window only -/

section PVU
variable {n : ℕ} {σ : Type} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι)

open PV PV.Frame

theorem phi_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (l r : ℕ) :
    PV.Local (S ∪ F.win l r) (F.phi f W l r) := by
  have h₀ : F.win l r ⊆ S ∪ F.win l r := subset_union_right
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by simp only [F.gap_splice h₀]

theorem oneL_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (l : ℕ)
    (j : ι) : PV.Local (S ∪ F.win (l+1) 0) (F.oneL f W l j) := by
  have h₁ : F.win (l+1) 0 ⊆ S ∪ F.win (l+1) 0 := subset_union_right
  have h₀ : F.win l 0 ⊆ S ∪ F.win (l+1) 0 := (F.win_mono (by omega) le_rfl).trans h₁
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by
    simp only [eI, F.Δ_splice h₀, F.Δ_splice h₁, F.gap_splice h₀, F.gap_splice h₁]

theorem oneR_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (r : ℕ)
    (j : ι) : PV.Local (S ∪ F.win 0 (r+1)) (F.oneR f W r j) := by
  have h₁ : F.win 0 (r+1) ⊆ S ∪ F.win 0 (r+1) := subset_union_right
  have h₀ : F.win 0 r ⊆ S ∪ F.win 0 (r+1) := (F.win_mono le_rfl (by omega)).trans h₁
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by
    simp only [bI, F.Δ_splice h₀, F.Δ_splice h₁, F.gap_splice h₀, F.gap_splice h₁]

theorem mixD_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (l r : ℕ)
    (j : ι) : PV.Local (S ∪ F.win (l+1) (r+1)) (F.mixD f W l r j) := by
  have h₄ : F.win (l+1) (r+1) ⊆ S ∪ F.win (l+1) (r+1) := subset_union_right
  have h₁ : F.win l r ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) (by omega)).trans h₄
  have h₂ : F.win (l+1) r ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono le_rfl (by omega)).trans h₄
  have h₃ : F.win l (r+1) ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) le_rfl).trans h₄
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by
    simp only [dI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃, F.Δ_splice h₄,
      F.gap_splice h₂, F.gap_splice h₄]

theorem mixBC_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (l r : ℕ)
    (j k : ι) : PV.Local (S ∪ F.win (l+1) (r+1)) (F.mixBC f W l r j k) := by
  have h₄ : F.win (l+1) (r+1) ⊆ S ∪ F.win (l+1) (r+1) := subset_union_right
  have h₁ : F.win l r ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) (by omega)).trans h₄
  have h₃ : F.win l (r+1) ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) le_rfl).trans h₄
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by
    simp only [bI, cI, eI, F.Δ_splice h₁, F.Δ_splice h₃, F.Δ_splice h₄,
      F.gap_splice h₁, F.gap_splice h₃, F.gap_splice h₄]

theorem mixBE_union {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) (l r : ℕ)
    (j k : ι) : PV.Local (S ∪ F.win (l+1) (r+1)) (F.mixBE f W l r j k) := by
  have h₄ : F.win (l+1) (r+1) ⊆ S ∪ F.win (l+1) (r+1) := subset_union_right
  have h₁ : F.win l r ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) (by omega)).trans h₄
  have h₂ : F.win (l+1) r ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono le_rfl (by omega)).trans h₄
  have h₃ : F.win l (r+1) ⊆ S ∪ F.win (l+1) (r+1) := (F.win_mono (by omega) le_rfl).trans h₄
  exact (hW.mono subset_union_left).scalar _ fun u v w _ => by
    simp only [bI, eI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃,
      F.gap_splice h₁, F.gap_splice h₂, F.gap_splice h₄]

/-- **The union form for an admissible shell, in cells.** If `W` is local on the cells `S` (ANY set of
cells) and the possible connectors have interval supports meeting the principal, then the shell of an
admissible index is local on `S`, the principal and the supports of its connectors. -/
theorem shell_union {conn : Finset ι}
    (hc : ∀ j ∈ conn, PV.IsIval (F.atom j).sup ∧ ∃ i ∈ (F.atom j).sup, i ∈ F.P)
    {S : Finset (Fin n)} {W : PV.Mat n σ} (hW : PV.Local S W) (f : ℝ → ℝ) {t : ShellIx ι}
    (ht : t ∈ ShellIx.admissible F conn) :
    PV.Local (S ∪ (F.P ∪ (t.conns.map fun j => (F.atom j).sup).foldr (· ∪ ·) ∅)) (t.pv F f W) := by
  rw [I1QNat.mem_admissible] at ht
  cases t with
  | base =>
    show PV.Local (S ∪ (F.P ∪ ∅)) (F.phi f W 0 0)
    exact (phi_union F hW f 0 0).mono (union_subset_union subset_rfl subset_union_left)
  | oneL l j =>
    obtain ⟨⟨-, hj⟩, hl⟩ := ht
    obtain ⟨hiv, hm⟩ := hc j hj
    show PV.Local (S ∪ (F.P ∪ ((F.atom j).sup ∪ ∅))) (F.oneL f W l j)
    refine (oneL_union F hW f l j).mono (union_subset_union subset_rfl ?_)
    intro x hx
    have := F.cover_left hiv hl hm hx
    simp only [mem_union, notMem_empty, or_false] at this ⊢
    exact this
  | oneR r j =>
    obtain ⟨⟨-, hj⟩, hr⟩ := ht
    obtain ⟨hiv, hm⟩ := hc j hj
    show PV.Local (S ∪ (F.P ∪ ((F.atom j).sup ∪ ∅))) (F.oneR f W r j)
    refine (oneR_union F hW f r j).mono (union_subset_union subset_rfl ?_)
    intro x hx
    have := F.cover_right hiv hr hm hx
    simp only [mem_union, notMem_empty, or_false] at this ⊢
    exact this
  | mixD l r j =>
    obtain ⟨⟨-, -, hj⟩, hl, hr⟩ := ht
    obtain ⟨hiv, -⟩ := hc j hj
    show PV.Local (S ∪ (F.P ∪ ((F.atom j).sup ∪ ∅))) (F.mixD f W l r j)
    refine (mixD_union F hW f l r j).mono (union_subset_union subset_rfl ?_)
    intro x hx
    have := F.cover_both hiv hl hr hx
    simp only [mem_union, notMem_empty, or_false]
    exact Or.inr this
  | mixBC l r j k =>
    obtain ⟨⟨-, -, hj, hk⟩, hr, hl⟩ := ht
    obtain ⟨hivj, b, hb, hbP⟩ := hc j hj
    obtain ⟨hivk, b', hb', hbP'⟩ := hc k hk
    show PV.Local (S ∪ (F.P ∪ ((F.atom j).sup ∪ ((F.atom k).sup ∪ ∅)))) (F.mixBC f W l r j k)
    refine (mixBC_union F hW f l r j k).mono (union_subset_union subset_rfl ?_)
    intro x hx
    have := F.cover hivk hivj hl ⟨b', hb', (F.mem_P.mp hbP').1⟩ hr ⟨b, hb, (F.mem_P.mp hbP).2⟩ hx
    simp only [mem_union, notMem_empty, or_false] at this ⊢
    tauto
  | mixBE l r j k =>
    obtain ⟨⟨-, -, hj, hk⟩, hr, hl⟩ := ht
    obtain ⟨hivj, b, hb, hbP⟩ := hc j hj
    obtain ⟨hivk, b', hb', hbP'⟩ := hc k hk
    show PV.Local (S ∪ (F.P ∪ ((F.atom j).sup ∪ ((F.atom k).sup ∪ ∅)))) (F.mixBE f W l r j k)
    refine (mixBE_union F hW f l r j k).mono (union_subset_union subset_rfl ?_)
    intro x hx
    have := F.cover hivk hivj hl ⟨b', hb', (F.mem_P.mp hbP').1⟩ hr ⟨b, hb, (F.mem_P.mp hbP).2⟩ hx
    simp only [mem_union, notMem_empty, or_false] at this ⊢
    tauto

end PVU

/-! ## 2. Sites: the shells of a state -/

variable {L : ℕ}

/-- **Q1 of the plan, union form.** For an admissible shell `t` of the record `i`: if `g^off` of `i` is
supported on the cells `K` (any set of cells: e.g. its booking together with the cells outside a
cell-saturated zone), the rule's shell `Weak.A P X i t` is supported on the cells `K ∪ tBook X i t`.
Hypotheses are metadata: the booking of `i` is a booking, the positive atoms have interval bookings. -/
theorem A_suppU (P : Params) {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hpos : I1MSupp.PosIval X) {K : Finset (Fin X.part.n)}
    (hF : MFI.SupportedOn (X.part.phys K) (Weak.goff X i)) :
    MFI.SupportedOn (X.part.phys (K ∪ Weak.tBook X i t)) (Weak.A P X i t) := by
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  have hW : PV.Local K (Transfer.lift X.part (Weak.goff X i)) := Transfer.lift_local _ hF
  have hc : ∀ j ∈ Weak.conn X i, PV.IsIval ((Weak.frame X i).atom j).sup ∧
      ∃ m ∈ ((Weak.frame X i).atom j).sup, m ∈ (Weak.frame X i).P := by
    intro j hj
    have hj' := hj
    simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj'
    exact ⟨hpos j (I1MSupp.conn_meets hbk hj).1, hj'.2⟩
  have hloc := shell_union (Weak.frame X i) hc hW (Weak.fd P X i) ht
  have hsub : K ∪ ((Weak.frame X i).P ∪
      (t.conns.map fun j => ((Weak.frame X i).atom j).sup).foldr (· ∪ ·) ∅) ⊆
      K ∪ Weak.tBook X i t := by
    rw [hPb]
    exact subset_rfl
  exact PX.antisym_supp (Transfer.pull_supported _ (hloc.mono hsub))

/-- **The same for the completed shell** `I1WPrim.shellS` (the rule's shell averaged over the plus
labels). -/
theorem shellS_suppU (P : Params) (cs : I1WPrim.Units L) {X : State L} {i : X.ord.idx}
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i)
    (hbk : X.part.IsBooking (X.ord.entry i).book) (hpos : I1MSupp.PosIval X)
    {K : Finset (Fin X.part.n)} (hF : MFI.SupportedOn (X.part.phys K) (Weak.goff X i)) :
    MFI.SupportedOn (X.part.phys (K ∪ Weak.tBook X i t)) (I1WPrim.shellS P cs X i t) := by
  unfold I1WPrim.shellS
  refine IntervalAverage.SupportedOn.sum' _ fun y _ => PX.WeakB.supp_smul _ ?_
  exact A_suppU P (X := { X with plus := y }) (i := i) ht hbk hpos hF

end QUZp

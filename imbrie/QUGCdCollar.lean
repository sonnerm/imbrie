import imbrie.QUGCdStmt
import imbrie.QULaRefute
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUDRExt

/-! # QUGCdCollar · (A2) fails on the local run at the collar: the existing route to (H1) is closed there

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §3 (finding F1).

The only Lean route to the support invariants on a run (`GF.SP2.runSC_succ`, `QUDRSupp.tabSupp_succ`,
`QUDRExt.atomSupp_ji`) derives T3's (BL), (BS) from T5's `I1TAdmOp.OpH` (`birthLoc_of`,
`birthSep_of`), whose clause `A2` (the declared guard contains the bookings of the atoms assigned to the
birth) comes from `GF.AdmC` (`GF.a2_of_admC`). On the LOCAL run of a row this clause fails, for every
input and every rule, at QULa's collar birth (`QU_LA_log.md` §2): the local mask `maskL e r` is hard at
the collar site `lo e`, the start keeps a positive atom there booked on `{lo e − 1, lo e, lo e + 1}`, it
is assigned to the clock-0 birth `β` with `β.B.lo = lo e + 1`, and `β`'s guard (the witness's, soft at
`lo e`) starts at `lo e`.

* `predSite_mem_asgSites0` (generic, clock 0 of any completed run from the canonical start at a mask
  hard at `x`): `x − 1` is a site of the assigned bookings of every `B` with `B.lo ≤ x + 1 ≤ B.hi`;
* **`local_a2_fails`**: at a row witness of QULa's shape, for every rule `D` and every input `x`, the
  local run's clause (A2) fails at clock 0: some birth `τ` has an assigned booking site outside
  `clip S_τ`;
* **`not_opH_local`**: T5's `OpH` is false at clock 0 of the local run (so `I1TAdmOp.birthLoc_of`,
  `birthSep_of` do not apply), for every rule and input;
* **`not_localAdm`**: `QUDRExt.LocalAdm` (the hypothesis of `QUDRExt.ext_of_localAdm`,
  `atomSupp_runL_adm`) is false at EVERY input of such a row (not only at the soft-collar points of
  `QU_AUD_DR_log.md` F2); `rowWit_of_rowBase''` reads the witness off a row of `Dr''`'s catalogue;
* `field_out`, `bond_out`, **`bond_collar`**: the local sample is `(0, 1, 0)` off
  `box e`; in particular the bond `(lo e − 1, lo e)` of the local sample is `0` (the only coupling of
  the collar atom to the site `lo e − 1`; see the log for what this does and does not show).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdCollar

open MBL ImbrieModel PX PX.RS PX.SB PX.FH I1WRun PX.FC QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK I1OpStep
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Clock 0 of a run from the canonical start at a mask hard at `x` -/

section Clock0
variable {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {o : ℤ}
  {plus : Config L}

/-- **The collar atom is assigned and booked at `x − 1`.** At clock 0 of a completed run from the
canonical start at a mask hard at `x` (prefix depth `≥ 2`, `1 ≤ x`, `x + 1 < L`), for every `B` with
`B.lo ≤ x + 1 ≤ B.hi`, the site `x − 1` lies in the bookings of the atoms assigned to `B`. -/
theorem predSite_mem_asgSites0 (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder)
    (F0 : PP.Reg) (H : I1Hist.Hist) (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {B : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) :
    QULa.predSite x hx1 ∈
      asgSites (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) B := by
  obtain ⟨i, hi⟩ := QULa.exists_posIx (L := L) hK x hx
  obtain ⟨a, hk⟩ := QULa.start_posAtom_kind (n := n) (ω := ω0) (plus := plus) i hi
  have hb := QULa.start_posAtom_book (n := n) (ω := ω0) (plus := plus) i hi
  set Z := wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0) with hZ
  let j : Z.st.aIdx := Sum.inl (Sum.inr i)
  have hkj : (Z.st.atom j).kind = AtomKind.pos 2 a 1 (buf (Ival.point (x.val : ℤ))) := hk
  have hph : Z.st.part.phys (Z.st.atom j).book = buf (Ival.point (x.val : ℤ)) :=
    (phys_single (L := L) _).trans hb
  have hnt : ¬ (Z.st.atom j).IsTable := by
    rintro ⟨K, ρ, hK'⟩
    rw [hkj] at hK'
    cases hK'
  have hasg : AsgAtom Z B j := by
    refine (I1RLStep.asgAtom_iff Z B j).2 ?_
    rw [QULa.aset_of_pos hkj, hph]
    exact QULa.buf_inter_clip hxL hB1 hB2
  unfold asgSites
  refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hasg, hnt⟩, ?_⟩
  rw [hph]
  exact QULa.predSite_mem_buf x hx1

end Clock0

/-! ## 2. The local run of a row witness of QULa's shape -/

section Local
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **(A2) fails on the local run.** At a row witness whose mask is soft at the collar site `lo e`,
with a record `β` of clock `0` with `β.B.lo = lo e + 1` (prefix depth `≥ 2`, `1 ≤ lo e`,
`lo e + 1 < L`, `lo e + 1 ≤ hi e`): for EVERY rule `D` and EVERY input `x`, at clock 0 of the local
run some birth of the local history has an assigned booking site outside the clip of its guard. -/
theorem local_a2_fails (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (D : Diag L) (x : coords e → ℝ) :
    ∃ τ : TIx L (I1OpRun.birthsAt (decH r.1) 0),
      ¬ asgSites (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) ⊆ clip L (I1VCompose.tS τ) := by
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := QULa.failing_data hW h1 hL hQ hsoft hβ hk hB
  have hv := QULa.colSite_val (L := L) e h1 hL
  have hm' : (β.C, β.B, β.S) ∈ I1OpRun.birthsAt (decH r.1) 0 := hm
  obtain ⟨m, hmget⟩ := List.get_of_mem hm'
  have hBΛ : (clip L ((I1OpRun.birthsAt (decH r.1) 0).get m).2.1).Nonempty := by
    rw [hmget]
    exact QULa.clip_nonempty_of (x := QULa.colSite e h1 hL) (by omega) hB1 hB2
  let τ : TIx L (I1OpRun.birthsAt (decH r.1) 0) := ⟨m, hBΛ⟩
  have eB : tB τ = β.B := by
    show ((I1OpRun.birthsAt (decH r.1) 0).get m).2.1 = β.B
    rw [hmget]
  have eS : I1VCompose.tS τ = β.S := by
    show ((I1OpRun.birthsAt (decH r.1) 0).get m).2.2 = β.S
    rw [hmget]
  refine ⟨τ, fun hsub => ?_⟩
  have hmem := predSite_mem_asgSites0 (P0 := F.Pr γ (ofBox e x)) (n := F.n γ) (μ := maskL e r)
    (ω0 := ofBox e x) (o := 0) (plus := F.plus L) par' (WT F par' γ (ofBox e x)) D (ofBox e x)
    I1Geom.reg0 (decH r.1) hK hx (by have := hv; omega)
    (by omega) (B := β.B) hB1 hB2
  have hmem' : QULa.predSite (QULa.colSite e h1 hL) (by have := hv; omega) ∈
      asgSites (QUGCdStmt.passD F par' γ L e r D x 0) (tB τ) := by
    rw [eB]
    exact hmem
  have h2 := hsub hmem'
  rw [eS] at h2
  exact QULa.predSite_not_mem_clip (by have := hv; omega) hS h2

/-- **T5's `OpH` is false at clock 0 of the local run** of such a row, for every rule and input (its
clause `A2` fails at `β`): (BL), (BS) of the local run cannot be obtained from `I1TAdmOp.birthLoc_of`,
`birthSep_of` there. -/
theorem not_opH_local (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (D : Diag L) (x : coords e → ℝ) (F0 : PP.Reg) :
    ¬ I1TAdmOp.OpH (WT F par' γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x 0) F0
      (I1OpRun.birthsAt (decH r.1) 0) := by
  intro hO
  obtain ⟨τ, hτ⟩ := local_a2_fails hW hK h1 hL hQ hsoft hβ hk hB D x
  exact hτ (hO.A2 τ)

/-- **`QUDRExt.LocalAdm` is false at every input of such a row**: its clause `adm` (`GF.AdmC` of the
local history for the local run) gives (A2) at clock 0 (`GF.a2_of_admC`), which fails at `β`. So the
route `QUDRExt.ext_of_localAdm` / `atomSupp_runL_adm` is closed at such rows on all of `Dr''`, not only
at its soft-collar points. -/
theorem not_localAdm (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (x : coords e → ℝ) :
    ¬ QUDRExt.LocalAdm F par' γ L e r x := by
  intro h
  obtain ⟨τ, hτ⟩ := local_a2_fails hW hK h1 hL hQ hsoft hβ hk hB (F.D L) x
  exact hτ (GF.a2_of_admC h.adm 0 τ)

/-- A witness of a row of the new catalogue is a row witness of its key (with the principal). -/
theorem rowWit_of_rowBase'' {n : ℕ} {r : RowKey''} {ω : Disorder}
    (hω : ω ∈ rowBase'' F par' γ L e n r) :
    ∃ (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r.1 ω H μ j := by
  obtain ⟨hu, H, μ, hA, hm, hb, j, hs, hl, hq, -⟩ := hω
  exact ⟨H, μ, j, hu, hA, hm, hb, hs, hl, hq⟩

end Local

/-! ## 3. The local sample off `box e` -/

section Sample
variable {e : CD.Key}

theorem field_out (x : coords e → ℝ) {z : ℤ} (hz : z ∉ CD.box e) : field (ofBox e x) z = 0 := by
  simp [ofBox, QPT2Cat.ofSample, field, hz]

theorem bond_out (x : coords e → ℝ) {z : ℤ} (hz : z ∉ CD.box e) : bond (ofBox e x) z = 0 := by
  simp [ofBox, QPT2Cat.ofSample, bond, hz]

/-- **The bond `(lo e − 1, lo e)` of the local sample is `0`** (the bare bond term on the sites
`{k − 1, k}` reads `bond ω (o + k − 1)`; for `k = lo e`, `o = 0` this is the block of `lo e − 1`,
outside `box e`). -/
theorem bond_collar (x : coords e → ℝ) : bond (ofBox e x) (CD.lo e - 1) = 0 := by
  refine bond_out x ?_
  simp [CD.box]

end Sample

end QUGCdCollar

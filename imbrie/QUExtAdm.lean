import imbrie.QULaWit
import imbrie.QUJetExt
import imbrie.QUExtFar
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUExtAdm · the admissibility route to `ExtLateStmt` fails at EVERY point of `Dr''` of some rows
(worker QUExt)

Round of 2026-12-07 20:00, item 2, row `QUExt`. Log: `QU_EXT_log.md`.

`QPDRL.lean` names two routes to `ExtLateStmt`: `QUDRExt.ext_of_localAdm` (hypothesis `LocalAdm` at
every point of `Dr''`; reduced by `QUJetExt.extLate_F3_of_adm` to `AdmLate` + `StartSoftCollar`) and
`QUT1Ref.Fr''_eq_Fe` with `AtomSupp` of the local state. `QU_AUD_DR_log.md` F2 found that `LocalAdm`
can fail at SOFT-collar points (clause (A3)). This file shows, with QULa's collar atom
(`QU_LA_log.md`), that it fails at EVERY point, soft or hard collar, of a row whose witness is soft at
the collar `lo e` and has a clock-0 birth `β` with `B.lo = lo e + 1`:

* the local run starts at the mask `maskL e r`, HARD at `lo e` whatever the sample; its start keeps a
  positive atom at `lo e` with booking `{lo e − 1, lo e, lo e + 1}` (QULa), which is assigned to `β`;
* `AdmC` of the local history (clause (A2), `GF.a2_of_admC`) asks the declared guard `S` of `β` (the
  WITNESS's guard, `S.lo ≥ lo e` by `QULa.witness_guard_lo`) to contain that booking; `lo e − 1 ∉ S`.

Proved: **`not_admC_local`** (no completed run from the canonical start at `maskL e r`, at ANY sample
and parameters with prefix depth `≥ 2`, has `decH r.1` admissible), **`not_localAdm`** (`LocalAdm`
fails at every input `x`), `not_localAdm_on_Dr`, **`not_admLate`**, `not_localAdm_hyp`; and
`local_asg_off_guard` (the local run assigns to `β` an item booked off `β`'s guard, at every input:
the metadata reason why the table of `β` on the local run need not act on its own cell, so that
`AtomSupp` of the local state is not available either; the support failure itself reads values and is
not formalised). `farOffRest_at` records that at such a row `QUExt.FarOffRest` asks `FarOff` at every
point of `Dr''`. All conditional on the row shape (no witnessed row with a principal is known in Lean).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUExt

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FC QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK
open Birth.Geometry (Ival)

variable {L : ℕ}

section Local
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`AdmC` of the local history fails for every completed run from the canonical start at the local
mask**, at a row witness soft at the collar with a clock-0 birth `β`, `B.lo = lo e + 1` (any sample
`ω0` of the start, any gate sample `ω'`, any `W`, `D`, prefix depth `≥ 2`). -/
theorem not_admC_local (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e) (hsoft : μ (CD.lo e) = false)
    {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1)
    (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω' : Disorder) {P0 : Params}
    (hK : 2 ≤ PX.SB.K P0) (n0 : Birth.Stage.Numerics) (ω0 : Disorder) (plus : Config L) :
    ¬ GF.AdmC par W D ω' 0 (FC.fstartY P0 n0 (maskL e r) ω0 0 L plus) I1Geom.reg0 (decH r.1) := by
  intro hA
  obtain ⟨hx, hm, hB1, hB2, hS⟩ := QULa.failing_data hW h1 hL hQ hsoft hβ hk hB
  have hcv := QULa.colSite_val e h1 hL
  have hc1 : 1 ≤ (QULa.colSite e h1 hL).val := by omega
  have hcL : (QULa.colSite e h1 hL).val + 1 < L := by omega
  -- the birth `β` as a new table of clock 0 of the local run
  have hmem : (β.C, β.B, β.S) ∈ I1OpRun.birthsAt (decH r.1) 0 := hm
  obtain ⟨m, hmm⟩ := List.get_of_mem hmem
  have hBΛ : (clip L β.B).Nonempty := QULa.clip_nonempty_of hcL hB1 hB2
  let τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1) 0) := ⟨m, by rw [hmm]; exact hBΛ⟩
  have htB : I1OpStep.tB τ = β.B := by
    show ((I1OpRun.birthsAt (decH r.1) 0).get m).2.1 = β.B
    rw [hmm]
  have htS : I1VCompose.tS τ = β.S := by
    show ((I1OpRun.birthsAt (decH r.1) 0).get m).2.2 = β.S
    rw [hmm]
  have ha2 := GF.a2_of_admC hA 0 τ
  rw [htB, htS] at ha2
  -- the collar atom of the local start, kept by the pass of clock 0
  obtain ⟨i, hi⟩ := QULa.exists_posIx (L := L) hK (QULa.colSite e h1 hL) hx
  obtain ⟨a, hka⟩ := QULa.start_posAtom_kind (n := n0) (ω := ω0) (plus := plus) i hi
  have hb := QULa.start_posAtom_book (n := n0) (ω := ω0) (plus := plus) i hi
  set Z := wPassC par W (wRunC par W D ω' 0 (FC.fstartY P0 n0 (maskL e r) ω0 0 L plus) I1Geom.reg0
    (decH r.1) 0) with hZ
  obtain ⟨jj, hkZ, hph⟩ : ∃ jj : Z.st.aIdx, (Z.st.atom jj).kind =
      AtomKind.pos 2 a 1 (buf (Ival.point ((QULa.colSite e h1 hL).val : ℤ))) ∧
      Z.st.part.phys (Z.st.atom jj).book = buf (Ival.point ((QULa.colSite e h1 hL).val : ℤ)) :=
    ⟨Sum.inl (Sum.inr i), hka, (phys_single (L := L) _).trans hb⟩
  have hasg : AsgAtom Z β.B jj := by
    refine (I1RLStep.asgAtom_iff Z β.B jj).2 ?_
    rw [QULa.aset_of_pos hkZ, hph]
    exact QULa.buf_inter_clip hcL hB1 hB2
  have hnt : ¬ (Z.st.atom jj).IsTable := by
    rintro ⟨K, ρ, hK'⟩
    rw [hkZ] at hK'
    cases hK'
  have hsub : Z.st.part.phys (Z.st.atom jj).book ⊆ asgSites Z β.B :=
    Finset.subset_biUnion_of_mem (fun j => Z.st.part.phys (Z.st.atom j).book)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hasg, hnt⟩)
  have hy := ha2 (hsub (by rw [hph]; exact QULa.predSite_mem_buf _ hc1))
  exact QULa.predSite_not_mem_clip hc1 hS hy

/-- **`QUDRExt.LocalAdm` fails at EVERY input** (hard or soft collar) of a row witnessed as in
`not_admC_local`. -/
theorem not_localAdm (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (x : coords e → ℝ) : ¬ QUDRExt.LocalAdm F par' γ L e r x :=
  fun h => not_admC_local hW h1 hL hQ hsoft hβ hk hB par' (WT F par' γ (ofBox e x)) (F.D L)
    (ofBox e x) (P0 := F.Pr γ (ofBox e x)) hK (F.n γ) (ofBox e x) (F.plus L) h.adm

/-- **On the local run, `β` is assigned an item booked off `β`'s declared guard**, at every input
(`QULa.not_asgIn_wPass0` at the local start): `β`'s table is booked on the cell of `S` while the birth
matrix carries an atom booked on `lo e − 1 ∉ S`. -/
theorem local_asg_off_guard (hW : RowWit F par' γ L e r ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) (x : coords e → ℝ) :
    ¬ QPGLoc.AsgIn (F.Pr γ (ofBox e x)) (clip L β.S)
      (wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x 0)) β.C β.B := by
  obtain ⟨hx, -, hB1, hB2, hS⟩ := QULa.failing_data hW h1 hL hQ hsoft hβ hk hB
  have hcv := QULa.colSite_val e h1 hL
  exact QULa.not_asgIn_wPass0 (P0 := F.Pr γ (ofBox e x)) (n := F.n γ) (μ := maskL e r)
    (ω0 := ofBox e x) (o := 0) (plus := F.plus L) par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x)
    I1Geom.reg0 (decH r.1) (F.Pr γ (ofBox e x)) hK hx (by omega) (by omega) hB1 hB2 hS

/-- **Non-vacuity of the shape**: QULa's concrete witness (`QULa.rowWit_W`, family `F3 P q`, every
`P, q, par', γ`) has it, so for its row key `LocalAdm` fails at EVERY input. (That witness has no
principal: it says nothing about a `Dr''`.) -/
theorem not_localAdm_W (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (x : coords QULa.eW → ℝ) :
    ¬ QUDRExt.LocalAdm (QXFinal3.F3 P q) par' γ QULa.LW QULa.eW (QULa.rW P q par' γ) x :=
  not_localAdm (QULa.rowWit_W P q par' γ) (QULa.K_F3 P q γ) (by show (1 : ℤ) ≤ 5; norm_num)
    (by show (5 : ℤ) + 1 < 647; norm_num) (by show (5 : ℤ) + 1 ≤ 6; norm_num) (QULa.μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num) x

end Local

/-! ## At a witnessed new row (`rowBase''`) -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : RowKey''}

/-- A `rowBase''` witness is a `RowWit` of the row's `RowKey` part. -/
theorem rowWit_of_mem {ω : Disorder} (hω : ω ∈ rowBase'' F par' γ L e n r) :
    ∃ H μ j, RowWit F par' γ L e r.1 ω H μ j := by
  obtain ⟨hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hω
  exact ⟨H, μ, j, hu, hA, hμ, hBt, hj, hk, hm⟩

/-- **`LocalAdm` fails at every point of `Dr''`** of a witnessed new row of QULa's shape. -/
theorem not_localAdm_on_Dr {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r.1 ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) :
    ∀ x ∈ Dr'' F par' γ L e n r, ¬ QUDRExt.LocalAdm F par' γ L e r.1 x :=
  fun x _ => not_localAdm hW hK h1 hL hQ hsoft hβ hk hB x

/-- **`QUJetExt.AdmLate` is false** as soon as one witnessed new row of a later clock with a point in
`Dr''` has QULa's shape. -/
theorem not_admLate (hne : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r) {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r.1 ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) : ¬ QUJetExt.AdmLate F par' γ :=
  fun hA => not_admC_local hW h1 hL hQ hsoft hβ hk hB par' (WT F par' γ (ofBox e x)) (F.D L)
    (ofBox e x) (P0 := F.Pr γ (ofBox e x)) hK (F.n γ) (ofBox e x) (F.plus L) (hA L e n r hne h0 x hx)

/-- **The hypothesis of `QUDRExt.ext_of_localAdm` / `QUJetExt.extLate_F3_of_localAdm` is false** at
such a row (as soon as `Dr''` has a point). -/
theorem not_localAdm_hyp (hne : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r) {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r.1 ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) :
    ¬ (∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, QUDRExt.LocalAdm F par' γ L e r.1 x) :=
  fun h => not_localAdm hW hK h1 hL hQ hsoft hβ hk hB x (h L e n r hne h0 x hx)

/-- At such a row, `FarOffRest` asks `FarOff` at every point of `Dr''` (the subset where it is open
is all of `Dr''`). -/
theorem farOffRest_at (hFR : FarOffRest F par' γ) (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (h0 : jOf F.par e ≠ 0) {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r.1 ω H μ j) (hK : 2 ≤ PX.SB.K (F.P γ))
    (h1 : 1 ≤ CD.lo e) (hL : CD.lo e + 1 < L) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) :
    ∀ x ∈ Dr'' F par' γ L e n r, FarOff (QUT1Ref.stL F par' γ L e r.1 x) r.2 :=
  fun x hx => hFR L e n r hne h0 x hx (not_localAdm hW hK h1 hL hQ hsoft hβ hk hB x)

end Row

end QUExt

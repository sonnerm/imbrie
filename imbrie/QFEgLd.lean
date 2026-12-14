import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.I1ZDefs
import imbrie.QFEcFrzChk
import imbrie.QFEgNeed
import imbrie.QFGeoAgg
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEgLd · round four, geo's end, task `eg-ld`: the read interface `QFEcFrzChk.LeadSecL` of W6 (probe)

QA workflow, round four, track `enggeo`, Fable worker. New file; no existing file edited. Nothing here is a leaf
of record. The file answers three questions about `QFEcFrzChk.LeadSecL` (the read interface that turns the frozen
engine `QFEcFrz.Eng` into W6 `QPFRowRad.FrozenGR`).

**(a) Free own witness.**
* §1 `kind_eaU_bare`, `kind_eaU_table`: a correspondence `E : LocIso (UL L) Y Y'` sends a bare atom of source
  `src` to a bare atom of source `src`, and a table of core `K` to a table of core `K` (`ea_kind`).
* §2 `bareOK_runG`, `bareUniq_runG`: along ANY provider run copy `runG ρ R cn z` every bare atom carries the bare
  term of its source at the sample `z` (`I1RLRun.BareOK`), and there is at most one bare atom per source.
* §3 `dRow_bare`: for EVERY correspondence the read of a bare atom moves by the move of its bare term; the right
  side does not mention the correspondence. `sum_dRow_bare`, `sum_dRow_field`.
* §4 **`leadFree_rowC`**: at geo's row `rowC`, with `lead := OwnW.lead (QRM11.prov T F γ) L e c h (.free s)`,
  for every pair of samples, every base point and EVERY correspondence, the bare field atom of the site `s` is
  an exact leading set: `Σ_{j ∈ {j₀}} dRow = lead y − lead x`. So the lead clause holds with `βL = 0`, and the
  quantifier "every `LocIso`" of `LeadSecL` is harmless for a free witness. The one hypothesis that is not
  proved: the bare atom of `s` is still an atom of the all-frozen state at the base point at the row's clock.

**(c) Sector clause.**
* §5 `SecInv` (ONE definition, a hypothesis): the inventory of the atoms outside the leading set that see the
  labels. `sector_of_secInv`: it gives the sector clause of `LeadSecL` at `βS = βP + βT` (bookkeeping).
  **`outside_costs`** (a finding): the sector clause charges a non-table atom outside the leading set that sees
  the labels at twice its FULL envelope in EVERY column, whatever its true coefficient there. For a bare atom
  at floor `0` this is `2 Wc` per column. So every bare atom that sees the labels has to be in the leading set.
  `leadSecL_of_inv`, `leadSecL_bare`, **`leadSecL_free`**: `LeadSecL` from the pieces.

**(b) Core own witness (risk R2).** The decision and its reasons are in the worker's report. In Lean:
* §6 `sum_dRow_tab` (one leading table: its read moves by the difference of the two reads, for every
  correspondence, if the tables of that core at the moved state all read the same value). `LeadSecPsi`: the read
  interface with a frame-dependent leading part (`Lam z (π x x)` in place of `lead z`). `leadSecPsi_const`
  (`Iff.rfl`): at a frame-free leading part it is `LeadSecL`. **`frozenPsiGR_of_engL`**: the consumer check
  (`QPFRowRad.FrozenPsiGR` from (SEP-all), the frozen engine at any ledger and `LeadSecPsi`).
  `leadSecPsi_of_tab`: `LeadSecPsi` at `βL = 0` from the read identities of the core table and `SecInv`.
* §7 the consumer chain with a frame-dependent leading part: `SensPsiOff`, `sensPsiGR_off`,
  **`pair_of_framesPsi`** (`QFGeoAgg.pair_of_frames` with `Lam`), `frozenGR_of_psi_var` (the Φ form is the Psi
  form plus the frame variation of the leading part), `lam_frame_hom` (that variation vanishes when the leading
  part reads homogeneous births only), `RowLeafPsi`, `rowLeafPsi_of_rowLeafP`, `RestLeafPsi`,
  `restLeafPsi_of_restLeafS`, **`restLeafPsi_of_rowLeafPsi`** (the Psi analogue of
  `QFGeoAuditR3Top.restLeafS_of_rowLeafP`), **`frozen0_of_restLeafPsi`** (conclusion of
  `QFGeoAgg.frozen0_of_restLeafS` verbatim), **`rowLeafPsi_of_eng`** (the W6 clause of the Psi row leaf from
  `QFEcFrz.Eng`, (SEP-all) and `LeadSecPsi`).
* §8 `LamK` (a definition): the proposed leading part of a core own witness.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFEgLd

/-! ## 1. Kinds under a correspondence -/

section Kinds
open MBL Matrix ImbrieModel PX PX.PW I1ZDefs I1RLDefs QUNear

variable {L : ℕ}

theorem eraseρ_bare {k : AtomKind L} {src : Fin L ⊕ Fin (L + 1)} (h : eraseρ k = eraseρ (.bare src)) :
    k = .bare src := by
  cases k with
  | bare b => exact h
  | pos p x α I0 => cases h
  | table K r => cases h

theorem eraseρ_table {k : AtomKind L} {K : Finset (Fin L)} {r : ℝ} (h : eraseρ k = eraseρ (.table K r)) :
    ∃ r', k = .table K r' := by
  cases k with
  | bare b => cases h
  | pos p x α I0 => cases h
  | table K' r' =>
    have h' : AtomKind.table K' (0 : ℝ) = AtomKind.table K 0 := h
    injection h' with hK
    subst hK
    exact ⟨r', rfl⟩

/-- **A correspondence sends a bare atom of source `src` to a bare atom of source `src`.** -/
theorem kind_eaU_bare {Y Y' : GState L} (E : LocIso (UL L) Y Y') {j : Y.st.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hk : (Y.st.atom j).kind = .bare src) :
    (Y'.st.atom (eaU E j)).kind = .bare src := by
  have h : eraseρ (Y'.st.atom (E.ea ⟨j, Finset.subset_univ _⟩).1).kind = eraseρ (Y.st.atom j).kind :=
    E.ea_kind ⟨j, Finset.subset_univ _⟩
  rw [hk] at h
  rw [eaU_apply]
  exact eraseρ_bare h

/-- **A correspondence sends a table of core `K` to a table of core `K`** (the raw budget is not compared). -/
theorem kind_eaU_table {Y Y' : GState L} (E : LocIso (UL L) Y Y') {j : Y.st.aIdx}
    {K : Finset (Fin L)} {r : ℝ} (hk : (Y.st.atom j).kind = .table K r) :
    ∃ r', (Y'.st.atom (eaU E j)).kind = .table K r' := by
  have h : eraseρ (Y'.st.atom (E.ea ⟨j, Finset.subset_univ _⟩).1).kind = eraseρ (Y.st.atom j).kind :=
    E.ea_kind ⟨j, Finset.subset_univ _⟩
  rw [hk] at h
  rw [eaU_apply]
  exact eraseρ_table h

theorem isPos_of_not {n : ℕ} {d : Atom L n} (hb : ¬ d.IsBare) (ht : ¬ d.IsTable) : d.IsPos := by
  cases hk : d.kind with
  | bare src => exact absurd ⟨src, hk⟩ hb
  | pos p x α I0 => exact ⟨p, x, α, I0, hk⟩
  | table K r => exact absurd ⟨K, r, hk⟩ ht

theorem not_isPos_of_table {n : ℕ} {d : Atom L n} (ht : d.IsTable) : ¬ d.IsPos := by
  rintro ⟨p, x, α, I0, hk⟩
  obtain ⟨K, r, hk'⟩ := ht
  rw [hk] at hk'
  cases hk'

end Kinds

/-! ## 2. Bare atoms along the provider run copy -/

section BareRun
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a

variable {L : ℕ}

/-- At most one bare atom per source. -/
def BareUniq (Y : GState L) : Prop :=
  ∀ j j' src, (Y.st.atom j).kind = .bare src → (Y.st.atom j').kind = .bare src → j = j'

theorem bareOK_fstartY (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : I1RLRun.BareOK ω o (FC.fstartY P n μ ω o L plus) := by
  rintro (b | i) src hk
  · have hk' : AtomKind.bare b = AtomKind.bare src := hk
    injection hk' with hb
    subst hb
    rfl
  · exact absurd hk (by intro h; cases h)

theorem bareUniq_fstartY (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : BareUniq (FC.fstartY P n μ ω o L plus) := by
  rintro (b | i) (b' | i') src hk hk'
  · have h1 : AtomKind.bare b = AtomKind.bare src := hk
    have h2 : AtomKind.bare b' = AtomKind.bare src := hk'
    injection h1 with e1
    injection h2 with e2
    rw [e1, e2]
  · exact absurd hk' (by intro h; cases h)
  · exact absurd hk (by intro h; cases h)
  · exact absurd hk (by intro h; cases h)

theorem bareOK_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {ω : Disorder} {o : ℤ} (h : I1RLRun.BareOK ω o Y) : I1RLRun.BareOK ω o (FC.cpassC P Y π lng) := by
  rintro (j | i) src hk
  · exact h j src hk
  · exact absurd hk (by intro h; cases h)

theorem bareUniq_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : BareUniq Y) : BareUniq (FC.cpassC P Y π lng) := by
  rintro (j | i) (j' | i') src hk hk'
  · exact congrArg Sum.inl (h j j' src hk hk')
  · exact absurd hk' (by intro h; cases h)
  · exact absurd hk (by intro h; cases h)
  · exact absurd hk (by intro h; cases h)

/-- A new atom of a strong step is a table, in either table mode. -/
theorem outAtom_inr_kind {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    (outAtom g cn (.inr τ)).kind = .table (g.tCore τ) (g.rho τ) := by
  show (cond (cn τ)
      (⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ : Atom L g.part.n)
      (g.toStrongData.out.atom (.inr τ))).kind = _
  cases cn τ <;> rfl

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

theorem bareOK_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {ω : Disorder} {o : ℤ} (h : I1RLRun.BareOK ω o Z) :
    I1RLRun.BareOK ω o (outR (stepDataT P Z R' bs t) cn) := by
  rintro (j | τ) src hk
  · exact h j.1 src hk
  · exact absurd ((outAtom_inr_kind (stepDataT P Z R' bs t) cn τ).symm.trans hk) (by intro h'; cases h')

theorem bareUniq_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (h : BareUniq Z) :
    BareUniq (outR (stepDataT P Z R' bs t) cn) := by
  rintro (j | τ) (j' | τ') src hk hk'
  · exact congrArg Sum.inl (Subtype.ext (h j.1 j'.1 src hk hk'))
  · exact absurd ((outAtom_inr_kind (stepDataT P Z R' bs t) cn τ').symm.trans hk') (by intro h'; cases h')
  · exact absurd ((outAtom_inr_kind (stepDataT P Z R' bs t) cn τ).symm.trans hk) (by intro h'; cases h')
  · exact absurd ((outAtom_inr_kind (stepDataT P Z R' bs t) cn τ).symm.trans hk) (by intro h'; cases h')

end Step

/-- **Bare atoms keep their bare terms along the provider run copy** (any rotations, any table modes). -/
theorem bareOK_wRunR (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) {ω0 : Disorder} {o0 : ℤ}
    (h0 : I1RLRun.BareOK ω0 o0 Y0) (N : ℕ) :
    I1RLRun.BareOK ω0 o0 (wRunR par W R cn ω o Y0 F0 H N).Y := by
  induction N with
  | zero => exact fun j src hk => h0 j src hk
  | succ N ih =>
    rw [wRunR_succ]
    exact bareOK_outR W.P _ _ _ _ _ (bareOK_cpassC W.P _ _ _ ih)

/-- **At most one bare atom per source along the provider run copy.** -/
theorem bareUniq_wRunR (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (h0 : BareUniq Y0) (N : ℕ) :
    BareUniq (wRunR par W R cn ω o Y0 F0 H N).Y := by
  induction N with
  | zero => exact fun j j' src hk hk' => h0 j j' src hk hk'
  | succ N ih =>
    rw [wRunR_succ]
    exact bareUniq_outR W.P _ _ _ _ _ (bareUniq_cpassC W.P _ _ _ ih)

end BareRun

section BareRow
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a QPFRow QPRun

variable (ρ : FormalRow)

/-- **At a row: every bare atom of the run copy at the sample `z` carries the bare term of `ρ.emb z`.** -/
theorem bareOK_runG (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (N : ℕ) :
    I1RLRun.BareOK (ρ.emb z) 0 (runG ρ R cn z N).Y :=
  bareOK_wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist
    (bareOK_fstartY _ _ _ _ _ _) N

/-- **At a row: at most one bare atom per source.** -/
theorem bareUniq_runG (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (N : ℕ) :
    BareUniq (runG ρ R cn z N).Y :=
  bareUniq_wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist
    (bareUniq_fstartY _ _ _ _ _ _) N

end BareRow

/-! ## 3. The read of a bare atom along ANY correspondence -/

section BareRead
open MBL Matrix ImbrieModel PX PX.PW I1ZDefs I1RLDefs QUNear QUO2aRun QUO2a QPFRow QPFRowGen QPRun I1WRun
  QFEgNeed

variable {ρ : FormalRow}

/-- The readout contribution of the bare field term of the site `i`. -/
theorem rowC_field (pl : Config ρ.L) (ω : Disorder) (o : ℤ) (i : Fin ρ.L) :
    QFGeoExit.rowC ρ pl (bareTerm ω o (.inl i)) =
      field ω (o + (i.val : ℤ)) * (spinSign (ρ.u pl i) - spinSign (ρ.u' pl i)) := by
  simp only [QFGeoExit.rowC, bareTerm, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  ring

/-- The move of the readout contribution of the bare term of a kind (`0` for the other kinds). -/
def bareD (ρ : FormalRow) (pl : Config ρ.L) (ω ω' : Disorder) (o : ℤ) : AtomKind ρ.L → ℝ
  | .bare src => QFGeoExit.rowC ρ pl (bareTerm ω' o src) - QFGeoExit.rowC ρ pl (bareTerm ω o src)
  | _ => 0

/-- **The read of a bare atom moves by the move of its bare term, along EVERY correspondence.** -/
theorem dRow_bare {w w' : WSt ρ.L} (E : LocIso (UL ρ.L) w.Y w'.Y) {ω ω' : Disorder} {o : ℤ}
    (h : I1RLRun.BareOK ω o w.Y) (h' : I1RLRun.BareOK ω' o w'.Y) {j : w.Y.st.aIdx}
    {src : Fin ρ.L ⊕ Fin (ρ.L + 1)} (hk : (w.Y.st.atom j).kind = .bare src) :
    dRow w w' E j = QFGeoExit.rowC ρ w.Y.st.plus (bareTerm ω' o src) -
      QFGeoExit.rowC ρ w.Y.st.plus (bareTerm ω o src) := by
  unfold dRow
  rw [h' _ _ (kind_eaU_bare E hk), h _ _ hk]

/-- **A leading set of bare atoms**: its joint read is a function of the base roster and the two samples. -/
theorem sum_dRow_bare {w w' : WSt ρ.L} (E : LocIso (UL ρ.L) w.Y w'.Y) {ω ω' : Disorder} {o : ℤ}
    (h : I1RLRun.BareOK ω o w.Y) (h' : I1RLRun.BareOK ω' o w'.Y) (Ld : Finset w.Y.st.aIdx)
    (hLd : ∀ j ∈ Ld, (w.Y.st.atom j).IsBare) :
    ∑ j ∈ Ld, dRow w w' E j = ∑ j ∈ Ld, bareD ρ w.Y.st.plus ω ω' o (w.Y.st.atom j).kind := by
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨src, hk⟩ := hLd j hj
  rw [dRow_bare E h h' hk, hk]
  rfl

/-- **One bare field atom as the leading set.** -/
theorem sum_dRow_field {w w' : WSt ρ.L} (E : LocIso (UL ρ.L) w.Y w'.Y) {ω ω' : Disorder} {o : ℤ}
    (h : I1RLRun.BareOK ω o w.Y) (h' : I1RLRun.BareOK ω' o w'.Y) {j0 : w.Y.st.aIdx} {i : Fin ρ.L}
    (hk : (w.Y.st.atom j0).kind = .bare (.inl i)) :
    ∑ j ∈ ({j0} : Finset w.Y.st.aIdx), dRow w w' E j =
      (field ω' (o + (i.val : ℤ)) - field ω (o + (i.val : ℤ))) *
        (spinSign (ρ.u w.Y.st.plus i) - spinSign (ρ.u' w.Y.st.plus i)) := by
  rw [Finset.sum_singleton, dRow_bare E h h' hk, rowC_field, rowC_field]
  ring

end BareRead

/-! ## 4. (a) The free own witness at geo's row -/

section Free
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QRM12N
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QFEgNeed

theorem field_ofSample (Q : Finset ℤ) (z : crd Q → ℝ) (s : ℤ) :
    field (ofSample Q z) s = if hs : (s, (0 : Fin 3)) ∈ crd Q then z ⟨(s, 0), hs⟩ else 0 := by
  by_cases hq : s ∈ Q
  · have hc : (s, (0 : Fin 3)) ∈ crd Q := mem_crd hq 0
    show (if h : s ∈ Q then z ⟨(s, 0), mem_crd h 0⟩ else 0) = _
    simp only [hq, hc, ↓reduceDIte]
  · have hc : (s, (0 : Fin 3)) ∉ crd Q := fun h => hq (Finset.mem_product.1 h).1
    show (if h : s ∈ Q then z ⟨(s, 0), mem_crd h 0⟩ else 0) = _
    simp only [hq, hc, ↓reduceDIte]

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **(a) The lead clause of a free own witness, exact, for EVERY correspondence.** At geo's row `rowC`, any
route `rt`, any base point `x` and sample `y`, any `E : LocIso` between the two all-frozen states at the row's
clock: if `j₀` is the bare field atom of the site `s` in the base state, then `{j₀}` is a leading set whose
read moves exactly like `OwnW.lead (QRM11.prov T F γ) L e c h (.free s)`. -/
theorem leadFree_rowC {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow)
    (rt : RouteG (rowC T F γ sp L e c h)) (s : ℤ) (h0 : 0 ≤ s) (hL : s < (L : ℤ)) (hlt : s.toNat < L)
    (x y : crd (QuC e) → ℝ) (E : LocIso (UL L) (stFz rt x x).Y (stFz rt x y).Y)
    (j0 : (stFz rt x x).Y.st.aIdx)
    (hj0 : ((stFz rt x x).Y.st.atom j0).kind = .bare (.inl ⟨s.toNat, hlt⟩)) :
    ∑ j ∈ ({j0} : Finset (stFz rt x x).Y.st.aIdx), dRow (stFz rt x x) (stFz rt x y) E j =
      OwnW.lead (QRM11.prov T F γ) L e c h (.free s) y -
        OwnW.lead (QRM11.prov T F γ) L e c h (.free s) x := by
  have key := sum_dRow_field (ρ := rowC T F γ sp L e c h) E
    (bareOK_runG (rowC T F γ sp L e c h) _ _ x _) (bareOK_runG (rowC T F γ sp L e c h) _ _ y _) hj0
  have hpl : (stFz rt x x).Y.st.plus = F.plus L := QPFRowGen.runG_plus _ _ _ _ _
  have hf : ∀ z : crd (QuC e) → ℝ,
      field ((rowC T F γ sp L e c h).emb z) (0 + (((⟨s.toNat, hlt⟩ : Fin L) : ℕ) : ℤ)) =
        (if hs : (s, (0 : Fin 3)) ∈ crd (QuC e) then z ⟨(s, 0), hs⟩ else 0) := by
    intro z
    show field (ofSample (QuC e) z) (0 + ((s.toNat : ℕ) : ℤ)) = _
    rw [show (0 : ℤ) + ((s.toNat : ℕ) : ℤ) = s by omega]
    exact field_ofSample (QuC e) z s
  have ha : QRM11.afree F L h s =
      spinSign ((rowC T F γ sp L e c h).u (F.plus L) ⟨s.toNat, hlt⟩) -
        spinSign ((rowC T F γ sp L e c h).u' (F.plus L) ⟨s.toNat, hlt⟩) := by
    unfold QRM11.afree
    split_ifs with hh
    · rfl
    · exact absurd ⟨h0, hL⟩ hh
  rw [key, hpl, hf y, hf x]
  show _ = QRM11.afree F L h s * _ - QRM11.afree F L h s * _
  rw [ha]
  ring

end Free

/-! ## 5. (c) The sector clause: the inventory, and `LeadSecL` from the pieces -/

section Sector
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QPFRowRad QFEgNeed

variable {ρ : FormalRow}

/-- **The inventory of the sector clause (ONE definition; a HYPOTHESIS, not proved).** At a pair of states
`w`, `w'`, a correspondence `E`, a leading set `Ld` and a table ledger `tb` of the base state:

* `bare`: every bare atom that sees the row's labels is in the leading set (see `outside_costs`: outside it
  would be charged `2 Wc ε^{us · floor}` in every column, `2 Wc` at floor `0`);
* `pos`: per column `c ∈ S`, twice the envelopes `Wc |α_j| ε^{us · max(p_j, floor_c(supp j))}` of the POSITIVE
  atoms outside `Ld` that see the labels sum to at most `βP c`;
* `tab`: per column `c ∈ S`, twice the ledger entries of the TABLES outside `Ld` that see the labels sum to at
  most `βT c`.

Which share pays what (kinds of `QUBxRowsDR.PK`; [paper], not proved here; `us = 160`, `r ≈ 1`, tags `≥ 40`):
* every kind: a bare atom that sees the labels is never payable (`2 Wc`, `Wc ≥ 1`): clause `bare`. A table
  that sees the labels is payable only in a column far from its support (its ledger entry is at least `Wc`
  times the number of its bare atoms at the floor of the column): at `φ = 0` clause `tab` forces `βT ≥ 2 Wc`
  as soon as one table outside `Ld` sees the labels.
* `core m` (share `bt^m = ε^{r m}`): `pos` by the GRADE for the positive atoms on the own core block (born
  after the core, grade `≥ m`): holds at `φ = 0`. The positive atoms at the row's other affected sites (at
  distance `≥ 2 m + 1` from the box of the core, `QPGeoFz.safeK` (iii)) pay by the grade only if
  `us · p ≥ r m`; otherwise they need the profile.
* `free` (share `2/10`) and `low` (share `28/10`, of which `2` is the `βL` of the bare atom of the column): `pos`
  by the grade at `φ = 0`; a table that sees the labels must be in `Ld` if the column is in or next to its
  support.
* `up d` (share `bt^{d/Cbox} = ε^{r d / 2}`): `pos` holds at `φ = 0` only for `us · p ≥ r d / 2` (`d ≤ 12800 / r`
  at `p = 40`); beyond that, and for `tab`, the distance profile `φ` is needed. -/
def SecInv (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) (w w' : WSt ρ.L)
    (E : LocIso (UL ρ.L) w.Y w'.Y) (Ld : Finset w.Y.st.aIdx) (tb : ρ.κ → w.Y.st.aIdx → ℝ)
    (βP βT : ρ.κ → ℝ) : Prop :=
  (∀ j, j ∉ Ld → QFGeoExit.Sees ρ E j → ¬ (w.Y.st.atom j).IsBare) ∧
  (∀ c ∈ S, ∑ j ∈ Ldᶜ, (if (w.Y.st.atom j).IsPos ∧ QFGeoExit.Sees ρ E j then
      2 * QPS2.env Wc ε us (w.Y.st.atom j).weight (w.Y.st.atom j).grade 0
        (QRS4C.sFloor (φ c) (aSupp w.Y j)) else 0) ≤ βP c) ∧
  (∀ c ∈ S, ∑ j ∈ Ldᶜ, (if (w.Y.st.atom j).IsTable ∧ QFGeoExit.Sees ρ E j then 2 * tb c j else 0) ≤ βT c)

/-- **The inventory gives the sector clause of `LeadSecL`** at `βS = βP + βT` (bookkeeping). -/
theorem sector_of_secInv {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ} {w w' : WSt ρ.L}
    {E : LocIso (UL ρ.L) w.Y w'.Y} {Ld : Finset w.Y.st.aIdx} {tb : ρ.κ → w.Y.st.aIdx → ℝ}
    {βP βT : ρ.κ → ℝ} (h : SecInv S Wc ε us φ w w' E Ld tb βP βT) :
    ∀ ua : ρ.κ → w.Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd Wc ε us φ w.Y tb c j) →
      ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j then 2 * ua c j else 0) ≤ βP c + βT c := by
  intro ua _ hle c hc
  obtain ⟨hb, hp, ht⟩ := h
  refine le_trans ?_ (add_le_add (hp c hc) (ht c hc))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ∉ Ld := Finset.mem_compl.1 hj
  have hj1 := hle c hc j
  by_cases hs : QFGeoExit.Sees ρ E j
  · have hnb := hb j hjn hs
    by_cases ht' : (w.Y.st.atom j).IsTable
    · have hnp : ¬ (w.Y.st.atom j).IsPos := not_isPos_of_table ht'
      rw [QFEcFrz.aBd_tab ht'] at hj1
      simp only [hs, ht', hnp, and_true, ↓reduceIte, zero_add]
      linarith
    · have hpos : (w.Y.st.atom j).IsPos := isPos_of_not hnb ht'
      rw [QFEcFrz.aBd_ntab ht'] at hj1
      simp only [hs, ht', hpos, and_true, ↓reduceIte, add_zero]
      linarith
  · simp only [hs, and_false, ↓reduceIte, add_zero, le_refl]

/-- **FINDING. The sector clause charges an atom outside the leading set at its full envelope in every
column.** If the sector clause of `LeadSecL` holds at `βS` and a NON-TABLE atom `j` outside `Ld` sees the
labels, then `2 · env_c(j) ≤ βS c` at EVERY column `c ∈ S` (the clause quantifies over all coefficient families
under the envelope, not over the engine's own). For a bare atom whose support attains the floor `0` of the
column this reads `2 Wc ≤ βS c`. -/
theorem outside_costs {S : Finset ρ.κ} {Wc ε us : ℝ} (hW : 0 ≤ Wc) (hε : 0 ≤ ε) {φ : ρ.κ → Fin ρ.L → ℝ}
    {w w' : WSt ρ.L} {E : LocIso (UL ρ.L) w.Y w'.Y} {Ld : Finset w.Y.st.aIdx}
    {tb : ρ.κ → w.Y.st.aIdx → ℝ} (htb : ∀ c j, 0 ≤ tb c j) {βS : ρ.κ → ℝ}
    (hsec : ∀ ua : ρ.κ → w.Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd Wc ε us φ w.Y tb c j) →
      ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j then 2 * ua c j else 0) ≤ βS c)
    {j : w.Y.st.aIdx} (hj : j ∉ Ld) (hsee : QFGeoExit.Sees ρ E j) (hnt : ¬ (w.Y.st.atom j).IsTable) :
    ∀ c ∈ S, 2 * QPS2.env Wc ε us (w.Y.st.atom j).weight (w.Y.st.atom j).grade 0
      (QRS4C.sFloor (φ c) (aSupp w.Y j)) ≤ βS c := by
  intro c hc
  have hnn : ∀ c' j', 0 ≤ QFEcFrz.aBd Wc ε us φ w.Y tb c' j' :=
    fun c' j' => QFEcFrz.aBd_nonneg hW hε φ w.Y (fun _ => htb c' j')
  have h := hsec (fun c' j' => if j' = j then QFEcFrz.aBd Wc ε us φ w.Y tb c' j' else 0)
    (fun c' j' => by
      by_cases hjj : j' = j
      · rw [ite_eq_left hjj]
        exact hnn c' j'
      · exact le_of_eq (ite_eq_right hjj).symm)
    (fun c' _ j' => by
      by_cases hjj : j' = j
      · exact le_of_eq (ite_eq_left hjj)
      · rw [ite_eq_right hjj]
        exact hnn c' j') c hc
  have hsum : ∑ j' ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j' then
      2 * (if j' = j then QFEcFrz.aBd Wc ε us φ w.Y tb c j' else 0) else 0) =
      2 * QFEcFrz.aBd Wc ε us φ w.Y tb c j := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hsee, ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right hb, mul_zero, ite_self]
    · intro hn
      exact absurd (Finset.mem_compl.2 hj) hn
  have h2 : 2 * QFEcFrz.aBd Wc ε us φ w.Y tb c j ≤ βS c := by
    rw [← hsum]
    exact h
  rw [QFEcFrz.aBd_ntab hnt] at h2
  exact h2

/-- **`LeadSecL` from a lead clause and the inventory** (per pair and correspondence). -/
theorem leadSecL_of_inv {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ} {βL βP βT : ρ.κ → ℝ}
    (h : ∀ x y, Pr x y → ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
      ∃ Ld : Finset (stFz rt x x).Y.st.aIdx,
        |∑ j ∈ Ld, dRow (stFz rt x x) (stFz rt x y) E j - (lead y - lead x)| ≤ rho S βL x y ∧
        SecInv S Wc ε us φ (stFz rt x x) (stFz rt x y) E Ld ((Λ x y).a ρ.clock) βP βT) :
    QFEcFrzChk.LeadSecL rt Pr lead S Wc ε us φ Λ βL (fun c => βP c + βT c) := by
  intro x y hxy E
  obtain ⟨Ld, hl, hs⟩ := h x y hxy E
  exact ⟨Ld, hl, sector_of_secInv hs⟩

/-- **`LeadSecL` with a leading set of bare atoms**: the lead clause is then a statement about the roster of
the base state and the two samples only (`bareD`); no correspondence, no moved state. -/
theorem leadSecL_bare {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ} {βL βP βT : ρ.κ → ℝ}
    (h : ∀ x y, Pr x y → ∃ Ld : Finset (stFz rt x x).Y.st.aIdx,
      (∀ j ∈ Ld, ((stFz rt x x).Y.st.atom j).IsBare) ∧
      |∑ j ∈ Ld, bareD ρ (stFz rt x x).Y.st.plus (ρ.emb x) (ρ.emb y) 0 ((stFz rt x x).Y.st.atom j).kind -
        (lead y - lead x)| ≤ rho S βL x y ∧
      ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
        SecInv S Wc ε us φ (stFz rt x x) (stFz rt x y) E Ld ((Λ x y).a ρ.clock) βP βT) :
    QFEcFrzChk.LeadSecL rt Pr lead S Wc ε us φ Λ βL (fun c => βP c + βT c) := by
  refine leadSecL_of_inv fun x y hxy E => ?_
  obtain ⟨Ld, hLd, hl, hs⟩ := h x y hxy
  refine ⟨Ld, ?_, hs E⟩
  rw [sum_dRow_bare E (bareOK_runG ρ _ _ x _) (bareOK_runG ρ _ _ y _) Ld hLd]
  exact hl

end Sector

section FreeSec
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QRM12N
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QFEgNeed

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **(a) + (c): `LeadSecL` of a free own witness at `βL = 0`**, from the presence of the bare field atom of
the site `s` in the base state at the row's clock (NAMED hypothesis `hat`, first component) and the inventory
at the leading set `{j₀}`. -/
theorem leadSecL_free {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow)
    (rt : RouteG (rowC T F γ sp L e c h)) {Pr : (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → Prop}
    {S : Finset (crd (QuC e))} {Wc ε us : ℝ} {φ : crd (QuC e) → Fin L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two (rowC T F γ sp L e c h) rt.cn (baseFr rt x) x y) (crd (QuC e))}
    {βP βT : crd (QuC e) → ℝ} (s : ℤ) (h0 : 0 ≤ s) (hL : s < (L : ℤ)) (hlt : s.toNat < L)
    (hat : ∀ x y, Pr x y → ∃ j0 : (stFz rt x x).Y.st.aIdx,
      ((stFz rt x x).Y.st.atom j0).kind = .bare (.inl ⟨s.toNat, hlt⟩) ∧
      ∀ E : LocIso (UL L) (stFz rt x x).Y (stFz rt x y).Y,
        SecInv S Wc ε us φ (stFz rt x x) (stFz rt x y) E {j0}
          ((Λ x y).a (rowC T F γ sp L e c h).clock) βP βT) :
    QFEcFrzChk.LeadSecL rt Pr (OwnW.lead (QRM11.prov T F γ) L e c h (.free s)) S Wc ε us φ Λ
      (fun _ => 0) (fun k => βP k + βT k) := by
  refine leadSecL_of_inv fun x y hxy E => ?_
  obtain ⟨j0, hk, hs⟩ := hat x y hxy
  refine ⟨{j0}, ?_, hs E⟩
  rw [leadFree_rowC T F γ sp e c h rt s h0 hL hlt x y E j0 hk, sub_self, abs_zero]
  unfold rho
  exact Finset.sum_nonneg fun k _ => by rw [zero_mul]

end FreeSec

/-! ## 6. (b) One leading table, and the read interface with a frame-dependent leading part -/

section Psi
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QPFRowRad QFEgNeed

variable {ρ : FormalRow}

/-- **One leading table, along EVERY correspondence.** If `j₀` is a table of core `K` at the base state with
read `tx`, and every table of core `K` at the moved state reads `ty`, then `Σ_{j ∈ {j₀}} dRow = ty − tx`. -/
theorem sum_dRow_tab {w w' : WSt ρ.L} (E : LocIso (UL ρ.L) w.Y w'.Y) {j0 : w.Y.st.aIdx}
    {K : Finset (Fin ρ.L)} {r : ℝ} (hk : (w.Y.st.atom j0).kind = .table K r) {tx ty : ℝ}
    (hx : QFGeoExit.rowC ρ w.Y.st.plus (w.Y.st.atom j0).op = tx)
    (hy : ∀ (j' : w'.Y.st.aIdx) (r' : ℝ), (w'.Y.st.atom j').kind = .table K r' →
      QFGeoExit.rowC ρ w.Y.st.plus (w'.Y.st.atom j').op = ty) :
    ∑ j ∈ ({j0} : Finset w.Y.st.aIdx), dRow w w' E j = ty - tx := by
  obtain ⟨r', hk'⟩ := kind_eaU_table E hk
  rw [Finset.sum_singleton]
  unfold dRow
  rw [hy _ r' hk', hx]

/-- **The read interface of W6 with a frame-dependent leading part (PROPOSAL for a core own witness).**
`QFEcFrzChk.LeadSecL` with `lead z` replaced by `Lam z (π x x)`: the leading part at the frames of the base
point. The sector clause is verbatim. -/
def LeadSecPsi (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ) (βL βS : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
    ∃ Ld : Finset (stFz rt x x).Y.st.aIdx,
      |∑ j ∈ Ld, dRow (stFz rt x x) (stFz rt x y) E j -
        (Lam y (piR rt x x) - Lam x (piR rt x x))| ≤ rho S βL x y ∧
      ∀ ua : ρ.κ → (stFz rt x x).Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
        (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd Wc ε us φ (stFz rt x x).Y ((Λ x y).a ρ.clock) c j) →
        ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j then 2 * ua c j else 0) ≤ βS c

/-- At a frame-free leading part the Psi interface is `LeadSecL`. -/
theorem leadSecPsi_const (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ)
    (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ) (βL βS : ρ.κ → ℝ) :
    LeadSecPsi rt Pr (fun z _ => lead z) S Wc ε us φ Λ βL βS ↔
      QFEcFrzChk.LeadSecL rt Pr lead S Wc ε us φ Λ βL βS := Iff.rfl

/-- **Consumer check of the Psi interface: `FrozenPsiGR` at the share `βL + βS`** from (SEP-all), the frozen
row-level engine at any ledger selector and `LeadSecPsi` (`QFEcFrzChk.frozenGR_of_engL` with a frame-dependent
leading part). -/
theorem frozenPsiGR_of_engL {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : QFEcFrz.EngL ρ rt.cn Pr S (baseFr rt) Wc ε us φ Λ)
    (hread : LeadSecPsi rt Pr Lam S Wc ε us φ Λ βL βS) :
    FrozenPsiGR rt Pr Lam S (fun k => βL k + βS k) := by
  intro x y hxy
  obtain ⟨pl, hout⟩ := heng x y hxy
  obtain ⟨E, hE⟩ := hout.1 ρ.clock le_rfl
  obtain ⟨Ld, hl, hs⟩ := hread x y hxy E
  have e1 := hsep x y hxy
  have e2 := feG_baseFr rt x
  have key := QFEcFrzChk.frozen_of_frz (w := stFz rt x x) (w' := stFz rt x y)
    (fun c _ => abs_nonneg (x c - y c)) hE Ld (Lam x (piR rt x x)) (Lam y (piR rt x x)) βL βS hl hs
  rw [← e1, ← e2]
  exact key

/-- The same at the statement of record (canonical ledger). -/
theorem frozenPsiGR_of_eng {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : QFEcFrz.Eng ρ rt.cn Pr S (baseFr rt) Wc ε us φ)
    (hread : LeadSecPsi rt Pr Lam S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenPsiGR rt Pr Lam S (fun k => βL k + βS k) :=
  frozenPsiGR_of_engL hsep heng hread

/-- **The Psi interface at `βL = 0` from one leading table.** NAMED hypotheses, per pair: a table `j₀` of core
`K` at the base state reads `Lam x (π x x)`; every table of core `K` at the moved state reads `Lam y (π x x)`
(the single-state read identities: Type I's `QRS4C.coreTab_frz`); and the inventory at `{j₀}`. -/
theorem leadSecPsi_of_tab {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ} {βP βT : ρ.κ → ℝ}
    (h : ∀ x y, Pr x y → ∃ (j0 : (stFz rt x x).Y.st.aIdx) (K : Finset (Fin ρ.L)) (r : ℝ),
      ((stFz rt x x).Y.st.atom j0).kind = .table K r ∧
      QFGeoExit.rowC ρ (stFz rt x x).Y.st.plus ((stFz rt x x).Y.st.atom j0).op = Lam x (piR rt x x) ∧
      (∀ (j' : (stFz rt x y).Y.st.aIdx) (r' : ℝ), ((stFz rt x y).Y.st.atom j').kind = .table K r' →
        QFGeoExit.rowC ρ (stFz rt x x).Y.st.plus ((stFz rt x y).Y.st.atom j').op = Lam y (piR rt x x)) ∧
      ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
        SecInv S Wc ε us φ (stFz rt x x) (stFz rt x y) E {j0} ((Λ x y).a ρ.clock) βP βT) :
    LeadSecPsi rt Pr Lam S Wc ε us φ Λ (fun _ => 0) (fun c => βP c + βT c) := by
  intro x y hxy E
  obtain ⟨j0, K, r, hk, hx, hy, hs⟩ := h x y hxy
  refine ⟨{j0}, ?_, sector_of_secInv (hs E)⟩
  rw [sum_dRow_tab E hk hx hy, sub_self, abs_zero]
  unfold rho
  exact Finset.sum_nonneg fun k _ => by rw [zero_mul]

end Psi

/-! ## 7. (b) Geo's consumer chain takes a frame-dependent leading part -/

section Chain
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPDRA2 QRM12N QFGeoAgg

section Gen
open QPFRowRad
variable {ρ : FormalRow}

/-- **P5 for `Ψ = Φ − Lam` off the homogeneous births.** -/
def SensPsiOff (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y →
      |(PhiR rt y (piR rt x y) - Lam y (piR rt x y)) - (PhiR rt y (piR rt x x) - Lam y (piR rt x x))| ≤
        ∑ b ∈ (IxG rt).filter (fun b => ¬ Hom b), J b y * dist (piR rt x y b) (piR rt x x b)

/-- `SensPsiOff` is `SensPsiGR` at the zeroed weights. -/
theorem sensPsiGR_off {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (h : SensPsiOff rt D Pr Lam Hom J) : SensPsiGR rt D Pr Lam (offJ Hom J) := by
  refine ⟨fun b hb y hy => ?_, fun x y hxy => ?_⟩
  · unfold offJ
    split_ifs with hH
    · exact le_rfl
    · exact h.1 b hb hH y hy
  · refine (h.2 x y hxy).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold offJ
    split_ifs <;> simp

/-- A frame-free leading part: `SensOff` is `SensPsiOff`. -/
theorem sensPsiOff_const {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ} (lead : (ρ.κ → ℝ) → ℝ) (h : SensOff rt D Pr Hom J) :
    SensPsiOff rt D Pr (fun y _ => lead y) Hom J :=
  ⟨h.1, fun x y hxy => by
    simp only [sub_sub_sub_cancel_right]
    exact h.2 x y hxy⟩

/-- **The frame route in sum form with a frame-dependent leading part** (`QFGeoAgg.pair_of_frames` with `Lam`:
the gauge clause of `Lam`, W5 for `Ψ` off `Hom`, W4, W6 for `Ψ`, W7 in sum form). -/
theorem pair_of_framesPsi (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    {lead : (ρ.κ → ℝ) → ℝ} {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {S : Finset ρ.κ} {β' β : ρ.κ → ℝ}
    {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ} {θ : Bix → ρ.κ → ℝ}
    (gauge : GaugeGR (QRRA.routeAC ρ) D Pr)
    (lg : LeadGaugeGR (QRRA.routeAC ρ) D Pr Lam lead)
    (ctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (tc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (sens : SensPsiOff (QRRA.routeAC ρ) D Pr Lam Hom J)
    (rel : QRRA.RelModGC ρ Pr S θ)
    (frozen : FrozenPsiGR (QRRA.routeAC ρ) Pr Lam S β')
    (hsum : WSumOff (QRRA.routeAC ρ) D S J (QRM12.Mθ ρ 2 θ) Hom (fun k => β k - β' k)) :
    ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S β x y := by
  obtain ⟨N, hprod, hcl⟩ := hsum
  have hp : ProdGR (QRRA.routeAC ρ) D S (offJ Hom J) (QRM12.Mθ ρ 2 θ)
      (fun b k => if Hom b then 0 else N b k) := by
    intro b hb y hy k hk
    show offJ Hom J b y * _ ≤ (if Hom b then 0 else N b k)
    unfold offJ
    by_cases hH : Hom b
    · simp [hH]
    · simpa [hH] using hprod b hb hH y hy k hk
  have hc : ClosureG (QRRA.routeAC ρ) S β' (fun b k => if Hom b then 0 else N b k) β := by
    intro k hk
    have h := hcl k hk
    have e : ∑ b ∈ IxG (QRRA.routeAC ρ), (if Hom b then 0 else N b k) =
        ∑ b ∈ (IxG (QRRA.routeAC ρ)).filter (fun b => ¬ Hom b), N b k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hH : Hom b <;> simp [hH]
    show β' k + ∑ b ∈ IxG (QRRA.routeAC ρ), (if Hom b then 0 else N b k) ≤ β k
    rw [e]
    linarith
  exact bound_of_GR (Lam := Lam) hPd gauge lg (sensPsiGR_off sens)
    (QRM12.endGR_P6_ACD ρ (by norm_num) hD hgap θ hPd ctx tc rel) hp frozen hc

/-- **The Φ form is the Psi form plus the frame variation of the leading part.** If `Lam` has the gauge clause
against `lead` and its frame variation at the moved sample is at most `ρ_S(βV)`, then P4 for `Ψ = Φ − Lam` at
`β` gives P4 in Φ form (frame-free `lead`) at `β + βV`. -/
theorem frozenGR_of_psi_var {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {β βV : ρ.κ → ℝ} (lg : LeadGaugeGR rt D Pr Lam lead)
    (hv : ∀ x y, Pr x y → |Lam y (piR rt x y) - Lam y (piR rt x x)| ≤ rho S βV x y)
    (hf : FrozenPsiGR rt Pr Lam S β) : FrozenGR rt Pr lead S (fun k => β k + βV k) := by
  intro x y hxy
  have h1 := hf x y hxy
  have h2 := hv x y hxy
  have e1 : Lam y (piR rt x y) = lead y := lg.2 x y hxy
  have e2 : Lam x (piR rt x x) = lead x := lg.1 x (hPd x y hxy).1
  have e3 : (PhiR rt y (piR rt x x) - lead y) - (PhiR rt x (piR rt x x) - lead x) =
      ((PhiR rt y (piR rt x x) - Lam y (piR rt x x)) - (PhiR rt x (piR rt x x) - Lam x (piR rt x x))) -
        (Lam y (piR rt x y) - Lam y (piR rt x x)) := by
    rw [e1, e2]; ring
  have e4 : rho S (fun k => β k + βV k) x y = rho S β x y + rho S βV x y := by
    unfold rho
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e3, e4]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **The frame variation of the leading part vanishes when it reads homogeneous births only.** If `Lam z p`
reads the frame tuple `p` only at births of a set `I` of frozen births of `Hom`, then, under `HomAt` (with a
canonical rule and (TC) at the base points), `Lam y (π x y) = Lam y (π x x)` at every pair. -/
theorem lam_frame_hom (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j) {Hom : Bix → Prop}
    (hH : HomAt ρ Pr Hom) {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {I : Bix → Prop}
    (hI : ∀ b, I b → b ∈ IxG (QRRA.routeAC ρ) ∧ Hom b)
    (hloc : ∀ (z : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L), (∀ b, I b → p b = p' b) → Lam z p = Lam z p') :
    ∀ x y, Pr x y → Lam y (piR (QRRA.routeAC ρ) x y) = Lam y (piR (QRRA.routeAC ρ) x x) := by
  intro x y hxy
  refine hloc y _ _ fun b hb => ?_
  obtain ⟨hbI, hbH⟩ := hI b hb
  obtain ⟨u, hu, hK⟩ := hH x y hxy b hbI hbH
  exact piR_hom hD (htc x (hPd x y hxy).1) hbI hu hK

/-- **`SensPsiGR` gives `SensPsiOff` when the homogeneous births do not move** (`QRM12N.sensOff_of_sensGR` for
`Ψ`). -/
theorem sensPsiOff_of_sensPsiGR (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {Hom : Bix → Prop}
    {J : Bix → (ρ.κ → ℝ) → ℝ} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j) (hH : HomAt ρ Pr Hom)
    (h : SensPsiGR (QRRA.routeAC ρ) D Pr Lam J) : SensPsiOff (QRRA.routeAC ρ) D Pr Lam Hom J := by
  refine ⟨fun b hb _ y hy => h.1 b hb y hy, fun x y hxy => (h.2 x y hxy).trans (le_of_eq ?_)⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hn : Hom b
  · obtain ⟨u, hu, hK⟩ := hH x y hxy b hb hn
    rw [piR_hom hD (htc x (hPd x y hxy).1) hb hu hK, dist_self, mul_zero]
    simp [hn]
  · simp [hn]

end Gen

section Leaf
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **The row leaf with a frame-dependent leading part (PROPOSAL; the Psi form of
`QFGeoAuditR3Top.RowLeafP`).** `RowLeafP` with W5 and W6 stated for `Ψ = Φ − Lam` and the gauge clause of `Lam`
against the row's `lead`; W4, the share clause and W7 are verbatim. At `Lam := fun y _ => lead y` it is
`RowLeafP`. -/
def RowLeafPsi (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ)
    (β' : ρ.κ → ℝ),
    LeadGaugeGR (QRRA.routeAC ρ) D Pr Lam (OwnW.lead Λp L e c (c.rows.get v) o) ∧
    SensPsiGR (QRRA.routeAC ρ) D Pr Lam J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenPsiGR (QRRA.routeAC ρ) Pr Lam (QPDR.piv (P.d.pivot (P.d.group v))) β' ∧
    (∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      β' k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k)) ∧
    QFGeoLedP.WProdOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v)

/-- **The analytic leaves of one row in sum form, with a frame-dependent leading part (PROPOSAL; the Psi form
of `QFGeoAgg.RestLeafS`).** A set `Hom`, a leading part `Lam` with its gauge clause against the row's `lead`,
weights `J` with P5 for `Ψ = Φ − Lam` off `Hom`, a relative modulus `θ` (W4, unchanged), a share `β'` with P4
for `Ψ`, and the sum form of the products with room `betaFz (kind) − β'` (W7, unchanged). -/
def RestLeafPsi {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Hom : Bix → Prop) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (θ : Bix → ρ.κ → ℝ) (β' : ρ.κ → ℝ),
    LeadGaugeGR (QRRA.routeAC ρ) D Pr Lam (OwnW.lead Λp L e c (c.rows.get v) o) ∧
    SensPsiOff (QRRA.routeAC ρ) D Pr Lam Hom J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenPsiGR (QRRA.routeAC ρ) Pr Lam (QPDR.piv (P.d.pivot (P.d.group v))) β' ∧
    WSumOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Hom
      (fun k => betaFz C dstar (P.kind v k) - β' k)

variable {T F γ Λp C dstar sp}

/-- The leaf of record is the Psi form at a frame-free leading part. -/
theorem restLeafPsi_of_restLeafS {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (h : RestLeafS T F γ Λp C dstar sp P v o) : RestLeafPsi T F γ Λp C dstar sp P v o := by
  obtain ⟨Hom, J, θ, β', hs, hr, hf, hw⟩ := h
  exact ⟨Hom, fun y _ => OwnW.lead Λp L e c (c.rows.get v) o y, J, θ, β',
    leadGaugeGR_const _ _ _ _, sensPsiOff_const _ hs, hr, hf, hw⟩

/-- The row leaf of record is its Psi form at a frame-free leading part. -/
theorem rowLeafPsi_of_rowLeafP {G : DRGeoP} {Ld : Ledg} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (h : QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o) :
    RowLeafPsi T F γ Λp C dstar sp G Ld P v o := by
  obtain ⟨J, θ, β', hs, hr, hf, hβ, hw⟩ := h
  exact ⟨fun y _ => OwnW.lead Λp L e c (c.rows.get v) o y, J, θ, β', leadGaugeGR_const _ _ _ _,
    sensPsiGR_of_sensGR _ _ hs, hr, hf, hβ, hw⟩

/-- **Consumer check (the Psi analogue of `QFGeoAuditR3Top.restLeafS_of_rowLeafP`)**: the Psi row leaf gives
the Psi sum-form leaf, with (TC) on `D_c^{gap}` and `HomAt` at the clocked group set. -/
theorem restLeafPsi_of_rowLeafPsi {G : DRGeoP} {Ld : Ledg} {L : ℕ} (hD : QPGauge.Canon (F.D L))
    (hLd : QFGeoAuditR3Top.LedS Ld C dstar) {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hH : HomAt (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QFGeoAuditR2.HomGrpC T F γ G P v))
    (h : RowLeafPsi T F γ Λp C dstar sp G Ld P v o) : RestLeafPsi T F γ Λp C dstar sp P v o := by
  obtain ⟨Lam, J, θ, β', hl, hs, hr, hf, hβ, hw⟩ := h
  have hPd : ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      x ∈ QPGateL.domRGap T F γ L e c ∧ y ∈ QPGateL.domRGap T F γ L e c :=
    fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩
  exact ⟨QFGeoAuditR2.HomGrpC T F γ G P v, Lam, J, θ, β', hl,
    sensPsiOff_of_sensPsiGR hD hPd htc hH hs, hr, hf,
    QFGeoLedP.wSumOff_mono (QFGeoLedP.wSumOff_of_wProdOff hLd.eps_pos hLd.eps_lt hLd.A_nonneg
      hLd.D_nonneg hLd.r_nonneg hLd.r_le hLd.lam_lt hLd.const hw) (fun k hk => by
        have h1 := hβ k hk
        have h2 := hLd.fr (P.kind v k)
        linarith)⟩

/-- **Consumer check: the Psi form of the leaf gives W6 at the spread `−1` at the shares `betaFz`**, under the
hypotheses of `QFGeoAgg.frozen0_of_restLeafS`; the conclusion is that theorem's, verbatim. -/
theorem frozen0_of_restLeafPsi (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} (hD : QPGauge.Canon (F.D L)) {e : CD.Key}
    {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (g1 : GaugeGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (c1 : ∀ x ∈ QPGateL.domRGap T F γ L e c,
      ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
        SlicesOnGuardG (rowC T F γ sp L e c (c.rows.get v)) x b)
    (t1 : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (g0 : GaugeGR (QRRA.routeAC (rowC T F γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (h : RestLeafPsi T F γ Λp C dstar sp P v o) :
    FrozenGR (QRRA.routeAC (rowC T F γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => betaFz C dstar (P.kind v k)) := by
  obtain ⟨Hom, Lam, J, θ, β', hl, hs, hr, hf, hw⟩ := h
  have hPd : ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      x ∈ QPGateL.domRGap T F γ L e c ∧ y ∈ QPGateL.domRGap T F γ L e c :=
    fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩
  have hpair := pair_of_framesPsi (ρ := rowC T F γ sp L e c (c.rows.get v))
    (β := fun k => betaFz C dstar (P.kind v k)) hD
    (fun x hx b _ hb => testGap2_domRGap hϑ (c.rows.get v) x hx b hb.1) hPd g1 hl c1 t1 hs hr hf hw
  exact frozen0_of_pair (QFGeoNoCone.ixG_empty (QFGeoNoCone.tst_rowC_neg L e c (c.rows.get v))) hPd g0
    hpair

section Eng
open QFEgNeed

/-- **Consumer check: the Psi row leaf with its W6 clause from the frozen engine of record.** W5 for `Ψ`, the
gauge clause of `Lam`, W4, W7 and the share clause as hypotheses; W6 for `Ψ` at the share `βL + βS` from
(SEP-all), `QFEcFrz.Eng` at the row of record and the Psi read interface `LeadSecPsi` at the canonical ledger. -/
theorem rowLeafPsi_of_eng (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) {Wc ε us : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (Lam : ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) →
      (Bix → Frm (rowC T F γ sp L e c (c.rows.get v)).L) → ℝ)
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θ : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (hl : LeadGaugeGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) Lam
      (OwnW.lead Λp L e c (c.rows.get v) o))
    (hs : SensPsiGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) Lam J)
    (hr : QRRA.RelModGC (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) θ)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c (c.rows.get v))
      (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v)))
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))) Wc ε us φ)
    (hsep : SepAll (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hread : LeadSecPsi (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) Lam
      (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
        (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) βL βS) :
    RowLeafPsi T F γ Λp C dstar sp G Ld P v o := by
  have hf : FrozenPsiGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) Lam
      (QPDR.piv (P.d.pivot (P.d.group v))) (fun k => βL k + βS k) :=
    frozenPsiGR_of_eng hsep heng hread
  exact ⟨Lam, J, θ, fun k => βL k + βS k, hl, hs, hr, hf, hβ, hw⟩

end Eng

end Leaf

end Chain

/-! ## 8. (b) The proposed leading part of a core own witness -/

section LamDef
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun QUO2aRun QUO2a QPDRA2 QPFRow QPT2Cat QRM12N

/-- **The frame-dependent leading part of a core own witness at the pivot birth `b` (PROPOSAL, a definition
only).** The slice gap, at the row's two inside labels and the common context (`QRM11.inA`, `inA'`, `ctxA`), of
the birth matrix of `b` in the `Φ`-run at the sample `z` with the frame tuple `p` (`QFEgNeed.KPhi` at the
parameters of `z`). At `p = π x x`, `z = x` it is the slice gap of `KbG` (`QFEgNeed.kbG_eq`), i.e. the first
branch of `QRM11.lam`; at `p = π x y`, `z = y` it is the slice gap of the gauge-run matrix `KgCG`
(`QFEgNeed.kgCG_eq`, up to the parameters). -/
def LamK (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow)
    (b : PX.FH.BirthRec) (z : crd (QuC e) → ℝ) (p : Bix → Frm L) : ℝ :=
  I1WRun.lam (QFEgNeed.KPhi (rowC T F γ sp L e c h) z z p (b.k, b.C, b.B, b.S)) (clip L b.B) (clip L b.S)
      (QRM11.ctxA F L h b) (QRM11.inA F L h b) -
    I1WRun.lam (QFEgNeed.KPhi (rowC T F γ sp L e c h) z z p (b.k, b.C, b.B, b.S)) (clip L b.B) (clip L b.S)
      (QRM11.ctxA F L h b) (QRM11.inA' F L h b)

end LamDef

end QFEgLd

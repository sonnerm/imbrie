import imbrie.QRS5ZZc
import imbrie.QRS5ZRow
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5Bridge
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QUGCfStep
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QUZfDefs
import imbrie.QRS5PAsm

/-! # QRS5ZAsm · `ProvResid` of a provider run from the narrowed inputs `ProvIn`, and `ZoneInTR` at F3

Round of 2026-12-09, item S5Z, prefix `QRS5Z`. Log: `imbrie/QR_S5Z_log.md`.

`ProvIn` is what is LEFT of `QRS5P.ProvResid` after porting `QUZi.zc_run`:

* `step`: the zone bundle through a provider STEP (`ZCStepP`; the one-clock input that does not port);
* `reg`: `QUZ.RegF` of the provider's states (Hermiticity and (F-b); the register part is names only);
* `pass`, `hg`: the reach of one pass and gate one at the closures of the records booked in the zone;
* `asg`: the metadata assignment `QULh.AsgMR` of the FORMAL pass state (provider independent; the input
  of `QUZi.gs_loc` for `wRunC`);
* `rot`: `RotSupp` of the provider (a property of the provider: for `ownProv` it follows from
  `QRS5.rotSupp_own_zone`; for frozen frames it is the support of a frame read in another run);
* `span0`: `AtomSpan` of the atoms of the RULE's local run (`H2Rest4`, a hypothesis even there).

`provResid_of_in` derives all five fields of `ProvResid`; `zoneInTR_F3`, `ringInertEnd_qStarR`,
`ringInertHP_F3` are `QRS5P`'s with `ProvResid` replaced by `ProvIn`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QRS5Z

open PX.FC I1OpRun I1WRun QUO2aRun QUGCfStep QRS5 QRS5P QUZ

variable {L : ℕ}

section Asm
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The narrowed residual of one provider run** (see the header). -/
structure ProvIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) : Prop where
  step : ∀ k < jOf F.par e, ZCStepP par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R cn y k)
  pass : ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st)
      (runR F par' γ L e r R cn y k).Y
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R cn y k).Y.st.part.phys
      ((runR F par' γ L e r R cn y k).Y.st.ord.entry i).book ⊆ Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R cn y k).F (runR F par' γ L e r R cn y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R cn y k).Y i).Nonempty → c.2 = 1
  asg : ∀ k < jOf F.par e, QULh.AsgMR (WT F par' γ (ofBox e y)).P
    (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
      (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
    (Kz F par' γ L e r y (k + 1))
  rot : ∀ k < jOf F.par e, RotSupp
    (fun c => R k c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)))
    ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1))
  span0 : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y j).Y (3 * aR F γ e y (j + 1))

variable {r : RowKey} {y : coords e → ℝ} {R : Prov L} {cn : TabMode}

/-- **`ZC (Kz k)` along a provider run** (`QRS5Z.zc_runP` at the zone boxes `Kz`), from `ProvIn`. -/
theorem zc_row (RR : RowReg F par' γ L e r y) (P : ProvIn F par' γ L e r y R cn) :
    ∀ k ≤ jOf F.par e, ZC (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k) := by
  have h0 := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hb : BareF (startL F par' γ L e r y).st := fun j src hk' => ⟨h0.s.diag j, h0.s.bare j src hk'⟩
  have hz0 : ZC (Kz F par' γ L e r y 0) (runR F par' γ L e r R cn y 0) :=
    QUZ.F.zc_wRunC_zero par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0 _ I1Geom.reg0 (decH r.1) h0
      (fun c => ⟨_, Partition.single_cell c⟩) rfl _
  refine (zc_runP par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y) (fun k => Kz F par' γ L e r y (k + 1)) (jOf F.par e)
    hz0 hb (fun k hk => ?_)).1
  have hbk := (bareF_runR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) hb k).1
  exact
    { pm := QUZi.passMeta_of (P.reg k hk) (provMR RR R cn k hk.le).roster.st hbk RR.hL _
      pass := P.pass k hk
      gate := fun i hi c hc hne => P.hg k hk i hi c hc
        (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos _ i)))
      step := P.step k hk
      next := kz_sub_zoneStep _ ((local_clauses RR).1 k hk) }

/-- **`ProvResid` of a provider run from `ProvIn`**: all five fields. -/
theorem provResid_of_in {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (RR : RowReg F par' γ L e r y)
    (P : ProvIn F par' γ L e r y R cn) : ProvResid F par' γ L e r y R cn := by
  have Z : ZCRun F par' γ L e r y R cn :=
    ⟨fun k hk => zc_row RR P k hk.le, P.reg, P.pass, P.hg⟩
  exact
    { lg := fun k hk => lg_of_zc hW RR Z hk
      gs := fun k hk => gs_prov RR R cn hk (P.asg k hk)
      rot := P.rot
      span := fun j hj => span_prov RR R cn (P.span0 j hj)
      zpass := zpass_of_zc RR Z }

/-- **`ProvResid` at F3** at a point of a witnessed row from `ProvIn` (`γ` in the coupling range). -/
theorem provResid_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r' : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par'' γ' L' e' n r').Nonempty) {y' : coords e' → ℝ}
    (hy : y' ∈ Dr'' (QXFinal3.F3 P q) par'' γ' L' e' n r') {R' : Prov L'} {cn' : TabMode}
    (P1 : ProvIn (QXFinal3.F3 P q) par'' γ' L' e' r'.1 y' R' cn') :
    ProvResid (QXFinal3.F3 P q) par'' γ' L' e' r'.1 y' R' cn' := by
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  exact provResid_of_in hW (rowReg (QUDRFin.legal_F3 P q hγ) hne hy) P1

/-- **`ZoneInTR` at F3 from `ProvIn` of the two providers** (a witnessed row, `γ` in the coupling range). -/
theorem zoneInTR_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r' : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par'' γ' L' e' n r').Nonempty) {y' : coords e' → ℝ}
    (hy : y' ∈ Dr'' (QXFinal3.F3 P q) par'' γ' L' e' n r') {R1 R2 : Prov L'} {cn' : TabMode}
    (P1 : ProvIn (QXFinal3.F3 P q) par'' γ' L' e' r'.1 y' R1 cn')
    (P2 : ProvIn (QXFinal3.F3 P q) par'' γ' L' e' r'.1 y' R2 cn') :
    ZoneInTR (QXFinal3.F3 P q) par'' γ' L' e' r'.1 y' R1 R2 cn' := by
  exact QRS5P.zoneInTR_F3 P q hγ hne hy (provResid_F3 P q hγ hne hy P1) (provResid_F3 P q hγ hne hy P2)

end Asm

/-! ## The consumers, with `ProvResid` replaced by `ProvIn` -/

section Cons
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone QUO2a
open ImbrieModel.SLPolar

/-- **`QUP4.RingInertEndStmt` at `F3 P qStar`** from `ProvIn` of QUP4's pair of providers. -/
theorem ringInertEnd_qStarR {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hres : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ProvIn (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1)) ∧
        ProvIn (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv :=
  QRS5P.ringInertEnd_qStarR' hγ pv fun L e n r hne h0 x hx y hy =>
    ⟨provResid_F3 P QUConst.qStar hγ hne hy (hres L e n r hne h0 x hx y hy).1,
      provResid_F3 P QUConst.qStar hγ hne hy (hres L e n r hne h0 x hx y hy).2⟩

/-- **`QPD8b.RingInertHP` at `F3`** from `ProvIn` of the pair of providers at the points of `D`. -/
theorem ringInertHP_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3 P q).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3 P q) par' γ L e r.1 T D S Rx cn m₁ :=
  QRS5P.ringInertHP_F3' P q hγ hne T D hD S Rx cn m₁ hTT hloc fun x hx u hu hux =>
    ⟨provResid_F3 P q hγ hne (hD hux) (hres x hx u hu hux).1,
      provResid_F3 P q hγ hne (hD hux) (hres x hx u hu hux).2⟩

end Cons

end QRS5Z

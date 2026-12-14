import imbrie.QPGLocOp
import imbrie.QPRLVFX
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2

/-! # QPGLocRun · package GLOC: the two gate fields from values-locality at births

Round QA, package **GLOC**; log `QP_GLOC_log.md`.

Targets: `QXFinal3.Remaining3.gate` (`QPRLVGate.GateLocT1 (F3 P q) q.par1 γ`, field `lam`) and
`QPRLT2.RLT2Hyp.tests_loc` at `F3` (through RL2's `QPRLVGate.tests_loc_of`/`QPRLVFX.tests_loc_FX`,
which reduce it to `QPRLVGate.GateLocT2.lam`).

Both `lam` fields ask that the spectra of the birth matrix `K_β` agree in the two runs. By
`QPGLoc.lam_eq_of_birthLoc` this follows from **values-locality of the two post-pass states at the
birth** (`QPGLoc.BirthLoc`: a set `K`, a `LocIso K` with `ValAgree`, the assigned items inside `K`),
i.e. Lemma RL (iv) in its `I1RPVal`/`QLStep`/`QPRLCov` shape, read at the clock of the birth. The
two hypothesis structures are `BirthLocT1` and `BirthLocT2`; they name the two states exactly as
`GateLocT1`/`GateLocT2` do. The parameters `.a` agree (the families differ only in `rq`), by `rfl`.

Headlines: `gateLocT1_of`, `gateLocT2_of`, `gate_F3`, `tests_loc_F3`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT1Def

namespace QPGLoc

/-! ## T1 -/

section T1
open QPT1Price QPRLT1

/-- **Values-locality at the Type I births** (Lemma RL (iv), read at the state after the completed
pass of the birth's clock): at a row witness, for every recorded birth `β` of the restricted history
whose box lies in `resBox e`, the witness state and the local state are values-local at
`(β.C, β.B)` (`BirthLoc`). Same scope as `QPRLVGate.GateLocT1`. -/
structure BirthLocT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  loc : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      BirthLoc (WT F par' γ ω).P (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k))
        (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B

/-- **`GateLocT1` from values-locality at the births.** -/
theorem gateLocT1_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : BirthLocT1 F par' γ) :
    QPRLVGate.GateLocT1 F par' γ :=
  ⟨fun L e r ω H μ j hW β hβ hbox =>
    lam_eq_of_birthLoc (by dsimp [WT, RuleFam.Pr, RT.withRq]) (h.loc L e r ω H μ j hW β hβ hbox) _ _⟩

end T1

/-! ## T2 -/

section T2
open QPT2Cat QPT2Cover QPRLT2

/-- **Values-locality at the Type II births** (Lemma RL (iv) for the class's formal run at
`ext Q ω` against `QPT2RL.fullRun` at `ω`, horizon `j`, read after the completed pass of the
birth's clock). Same scope as `QPRLVGate.GateLocT2` and `RLT2Hyp.tests_loc`. -/
structure BirthLocT2 (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          BirthLoc (wpar T F γ ω).P (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (FC.wPassC T.fp (wpar T F γ ω) (QPT2RL.fullRun T F γ L ω j k))
            (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k))
            q.1 q.2.1

/-- **`GateLocT2` from values-locality at the births.** -/
theorem gateLocT2_of {T : T2Par} {F : RuleFam} {γ : ℝ} (h : BirthLocT2 T F γ) :
    QPRLVGate.GateLocT2 T F γ :=
  ⟨fun L ω j i t hf c hloc k q hq hbox =>
    lam_eq_of_birthLoc (by dsimp [wpar, RuleFam.Pr, RT.withRq]) (h.loc L ω j i t hf c hloc k q hq hbox) _ _⟩

end T2

/-! ## At FIN3's family -/

section F3
open QXFinal3 QPT2Cat QPT2Cover QPRLT2

/-- **The field `Remaining3.gate`** from values-locality at the Type I births. -/
theorem gate_F3 (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → BirthLocT1 (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  fun γ hγ => gateLocT1_of (h γ hγ)

/-- **The field `RLT2Hyp.tests_loc` at FIN3's family** (`T3 P q`, `F3 P q`, the range) from
values-locality at the Type II births. -/
theorem tests_loc_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ)
    (h : BirthLocT2 (T3 P q) (F3 P q) γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P q) γ ω L j).aIdx), CapFail (F3 P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c → ∀ k, ∀ q' ∈ I1OpRun.birthsAt c.hist k,
          locBox (T3 P q) (F3 P q) γ L (QuC (key (F3 P q) γ ω L j i))
            (Qu (key (F3 P q) γ ω L j i)) c ω k q' ⊆
              Qu (key (F3 P q) γ ω L j i) →
            I1WAgree.GapOK (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
              (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
              (FC.wPassC (T3 P q).fp
                (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
                (frun (T3 P q) (F3 P q) γ L (Qu (key (F3 P q) γ ω L j i)) c
                  (ext (QuC (key (F3 P q) γ ω L j i)) ω) k)) q' :=
  QPRLVFX.tests_loc_FX hγ (QPConstEx.T2of_ϑ_one _ _ _) (gateLocT2_of h)

end F3

end QPGLoc

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPGLoc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3 QPT2Cat QPT2Cover QPRLT2

theorem tests_loc_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (h : BirthLocT2 (T3g Crec P q) (F3g Crec P q) γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c → ∀ k, ∀ q' ∈ I1OpRun.birthsAt c.hist k,
          locBox (T3g Crec P q) (F3g Crec P q) γ L (QuC (key (F3g Crec P q) γ ω L j i))
            (Qu (key (F3g Crec P q) γ ω L j i)) c ω k q' ⊆
              Qu (key (F3g Crec P q) γ ω L j i) →
            I1WAgree.GapOK (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
              (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
              (FC.wPassC (T3g Crec P q).fp
                (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
                (frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
                  (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) k)) q' :=
  QPRLVFX.tests_loc_FX hγ (QPConstEx.T2ofg_ϑ_one Crec _ _ _) (gateLocT2_of h)

end QPGLoc

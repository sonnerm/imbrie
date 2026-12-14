import imbrie.QFEcFrz
import imbrie.QFEgNeed
import imbrie.QFInrRegDef
import imbrie.QPRun
import imbrie.QPT2CatDef

/-! # Physical metadata on the tested guards

On a tested guard, the names of all the pass states up to and
including the birth clock can be identified with those of the
physical pass at the capped sample. This only compares metadata.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP QPRun QPT2Cat

namespace QAGauge

def Physical (F : RuleFam) (γ : ℝ) (ω : Disorder) {L : ℕ} (m : ℕ) : State L :=
  (gpassZ (F.Pr γ ω) (F.runAt γ ω L m).1).st

theorem physical_full {T : T2Par} {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st = Physical F γ ω k := by
  have hR := QUDelRun.runFacts (T := T) h hϑ hτ (L := L) hu
  have he : (QULg.ZF T F γ L ω j k).st = (F.runAt γ ω L k).1.st :=
    (QULg.st_full h hϑ hτ hu L j k hk).trans (hR.st_eq j k hk).symm
  have hn : I1JPass.NoRef (wpar T F γ ω).P (QULg.ZF T F γ L ω j k).st := by
    rw [he]
    exact hR.noRef k
  rw [I1JPass.gpassF_eq_of_noRef _ hn]
  exact congrArg (PX.RP.wstateZ (F.Pr γ ω)) he

theorem loc_pass {T : T2Par} {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hfp : T.fp.ϑ = T.ϑ)
    {L : ℕ} {e : CD.Key} {c : T2Class} {sp : ℕ → ℝ} {h : KRow} (ω₀ : Disorder)
    {x : crd (QuC e) → ℝ}
    (hR : QFInrRegDef.RowRegII (QRM12N.rowC T F γ sp L e c h) x h.t)
    (y : crd (QuC e) → ℝ) {A V : Finset (Fin L)} (hV : V ⊆ A) {Z : GState L} {m : ℕ}
    (hmid : QLRun.LocEq A Z (I1JPass.gpassF (wpar T F γ ω₀).P
      (QULt.Z2 T F γ L ω₀ (maskFn (Qu e) c) c.hist m))) :
    let ρ := QRM12N.rowC T F γ sp L e c h
    let t := QFEcFrz.two ρ (QUO2aRun.modeOf ρ.tst) (QFEgNeed.baseFr (QRRA.routeAC ρ) x) x y
    Nonempty (I1RLDefs.LocIso V (t.zA m) Z) := by
  intro ρ t
  obtain ⟨E, _⟩ := hmid
  obtain ⟨E₁⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)) (cn := QUO2aRun.modeOf ρ.tst)
    hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF m |>.2
  obtain ⟨E₂⟩ := QRLE.sameRoster_passZ2 (T := T) (L := L) hL c.hist (maskFn (Qu e) c) (ρ.emb x) ω₀ m
  refine ⟨(I1RLDefs.LocIso.ofRIso E₁ V).trans ?_⟩
  have he : I1RLDefs.LocIso V (I1JPass.gpassF (wpar T F γ (ρ.emb x)).P
      (QULt.Z2 T F γ L (ρ.emb x) (maskFn (Qu e) c) c.hist m)) Z :=
    (I1RLDefs.LocIso.ofRIso E₂ V).trans (E.mono hV).symm
  change I1RLDefs.LocIso V (I1JPass.gpassF (QPT1Def.WT F T.fp γ (ρ.emb x)).P
    (QPLR.fZ (QPT1Def.WT F T.fp γ (ρ.emb x)) (F.D L) (QPFRow.start ρ x) I1Geom.reg0 c.hist m)) Z
  rw [QRLE.WT_eq_wpar T F γ _ hfp]
  exact he

end QAGauge

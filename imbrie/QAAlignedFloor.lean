import imbrie.QAAlignedWidth
import imbrie.QAEncoderWidthRun

/-! # Lower clock prices in both histories -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {V : Finset (Fin L)}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {C : ℝ}

def PriceFloor (τ : ℝ) (p : PX.Params) (Y : GState L) : Prop :=
  ∀ i, τ ≤ p.rq L Y.st.part (Y.st.ord.entry i).book Y.st.k

omit [QRPC.Adm Crec] in
theorem price_floor (hγ : (F₀).InRange γ) {e : CD.Key} {c : QPT2Cat.T2Class}
    {T : QPT2Cat.T2Par} {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hx : x ∈ QPGateL.domRGap T F₀ γ L e c) (r : QPT2Cat.KRow) (cn : QUO2aRun.TabMode)
    (R : QUO2aRun.Prov L) (k : ℕ) :
    let ρ := QPFRow.rowII T F₀ γ L e c r
    PriceFloor (QPConstEx.τT P.densityBound) (QPFRow.W ρ x).P (QPFRow.runG ρ R cn x k).Y :=
  QAAligned.geo_rq (T := T) (x := x) (c := c) (e := e) (L := L) hγ hx r cn R k

omit [QRPC.Adm Crec] in
theorem floors (hγ : (F₀).InRange γ) {e : CD.Key} {c : QPT2Cat.T2Class}
    {T : QPT2Cat.T2Par} {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hx : x ∈ QPGateL.domRGap T F₀ γ L e c) (hy : y ∈ QPGateL.domRGap T F₀ γ L e c)
    (r : QPT2Cat.KRow) (k : ℕ) :
    let t := pair (QPFRow.rowII T F₀ γ L e c r) x y
    PriceFloor (QPConstEx.τT P.densityBound) t.W.P (t.rA k).Y ∧
      PriceFloor (QPConstEx.τT P.densityBound) t.W'.P (t.rB k).Y := by
  intro t
  exact ⟨price_floor hγ hx r t.cn t.R k, price_floor hγ hy r t.cn t.R1 k⟩

theorem widths_priced {j : ℕ} {Q : Finset ℤ} {T : QUNv.TwoRun L} {S : Finset (QPT2Cat.crd Q)}
    {x y : QPT2Cat.crd Q → ℝ} (hγ : (F₀).InRange γ)
    (h : ∀ c, c ∉ S → x c = y c) (hC : 100000 ≤ C)
    (hP : T.W.P = (F₀).Pr γ (QPT2Cat.ofSample Q x)) (hP' : T.W'.P = (F₀).Pr γ (QPT2Cat.ofSample Q y))
    (h0 : T.Y0'.st.part = T.Y0.st.part) (hf : (T.rB j).F = (T.rA j).F)
    (hw : PP.WFReg QPConstEx.parT j (T.rA j).F)
    (hr : QRS5P.RunMR T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H j)
    (hg : J4 T.W.P (T.rA j).Y.st)
    (ha : PriceFloor (QPConstEx.τT P.densityBound) T.W.P (T.rA j).Y)
    (hy : PriceFloor (QPConstEx.τT P.densityBound) T.W'.P (T.rB j).Y)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) :
    QAShell.WidthsOn T j e V P.densityBound ε₀ S (QAPair.dist C) (fun c => |x c - y c|) :=
  QAShell.widths_on (T := T) (Q := Q) (j := j) (V := V) (x := x) (y := y) (C := C)
    hγ h hC hP hP' h0 hf hw hr hg (fun i _ => ha i) (fun i _ => hy i) e

end QAAligned

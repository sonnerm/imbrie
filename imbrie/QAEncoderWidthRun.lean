import imbrie.QAEncoderWidth

/-! # Reading the width on a pair of provider runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW

namespace QAShell
variable {L j : ℕ} {R : PP.Reg} {Y Z : GState L} {C : ℝ} {Q : Finset ℤ}
  {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {S : Finset (QPT2Cat.crd Q)} {x y : QPT2Cat.crd Q → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ
local notation "d₀" => (fun c : QPT2Cat.crd Q => |x c - y c|)
local notation "φ₀" => (QAPair.dist C (L := L) (Q := Q))

variable {T : QUNv.TwoRun L} {V : Finset (Fin L)}

theorem part_of_reg (h0 : T.Y0'.st.part = T.Y0.st.part) (hf : (T.rB j).F = (T.rA j).F) :
    (T.rB j).Y.st.part = (T.rA j).Y.st.part := by
  cases j with
  | zero => exact h0
  | succ j => exact congrArg (I1OpStep.sPart L) hf

def WidthsOn {α : Type} (T : QUNv.TwoRun L) (j : ℕ) (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    (V : Finset (Fin L)) (ρ : ℝ≥0) (ε : ℝ) (S : Finset α) (φ : α → Fin L → ℝ)
    (dv : α → ℝ) : Prop :=
  ∀ i, (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book ⊆ V →
    let g := (T.rA j).Y.st.ord.entry i
    Width (Weak.win T.W.P (T.rA j).Y.st i)
      (Weak.win T.W'.P (T.rB j).Y.st (QUNear.eoU e i))
      (inverseWidth ρ ε g.grade) (localMove S φ dv g.anchor g.grade)

theorem widths_on (hγ : (F₀).InRange γ)
    (h : ∀ c, c ∉ S → x c = y c) (hC : 100000 ≤ C)
    (hP : T.W.P = (F₀).Pr γ (QPT2Cat.ofSample Q x)) (hP' : T.W'.P = (F₀).Pr γ (QPT2Cat.ofSample Q y))
    (h0 : T.Y0'.st.part = T.Y0.st.part) (hf : (T.rB j).F = (T.rA j).F)
    (hw : PP.WFReg QPConstEx.parT j (T.rA j).F)
    (hr : QRS5P.RunMR T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H j)
    (hg : J4 T.W.P (T.rA j).Y.st)
    (ha : ∀ i, (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book ⊆ V →
      QPConstEx.τT P.densityBound ≤ T.W.P.rq L (T.rA j).Y.st.part ((T.rA j).Y.st.ord.entry i).book
        (T.rA j).Y.st.k)
    (hy : ∀ i, (T.rB j).Y.st.part.phys ((T.rB j).Y.st.ord.entry i).book ⊆ V →
      QPConstEx.τT P.densityBound ≤ T.W'.P.rq L (T.rB j).Y.st.part ((T.rB j).Y.st.ord.entry i).book
        (T.rB j).Y.st.k)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) :
    WidthsOn T j e V P.densityBound ε₀ S φ₀ d₀ := by
  intro i hi
  have hj := hg.ord i
  have hs := hr.roster.st.ordJ3 i
  have hk : (T.rA j).Y.st.k = j+1 := hr.k
  have hb := hy (QUNear.eoU e i) (by rw [QUNv.eoU_book]; exact hi)
  have ha' := ha i hi
  rw [hP,hk] at hj
  rw [hP'] at hb
  rw [hP] at ha' hs
  rw [hP,hP']
  exact width_here hγ h hw hr.pcoh hk hC e (part_of_reg h0 hf) i (hr.roster.st.ordBk i)
    (hr.roster.st.ordAnc i) hj hs ha' hb

end QAShell

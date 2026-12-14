import imbrie.QAAlignedFloor

/-! # Width of an aligned pair -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {C : ℝ}

theorem initial_part (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) :
    (pair ρ x y).Y0'.st.part = (pair ρ x y).Y0.st.part :=
  (Eq.refl (PX.Partition.single ρ.L) : (pair ρ x y).Y0'.st.part = PX.Partition.single ρ.L).trans
    (Eq.refl (PX.Partition.single ρ.L))

theorem width_row (hγ : (F₀).InRange γ) (hC : 100000 ≤ C)
    {L : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class} (r : QPT2Cat.KRow) :
    let ρ := QPFRow.rowII T₀ F₀ γ L e c r
    let D := QPGateL.domRGap T₀ F₀ γ L e c
    ∀ x ∈ D, ∀ y ∈ D, ∀ (S : Finset (QPT2Cat.crd (QPT2Cat.QuC e))), (∀ z, z ∉ S → x z = y z) →
      let T := pair ρ x y
      QFInrRegDef.RowRegII ρ x ρ.clock →
      ∀ k < ρ.clock, QAGauge.Triangle.GateRead T e k → (T.rB k).F = (T.rA k).F →
      ∀ E V, QAShell.WidthsOn T k E V P.densityBound ε₀ S
        (QAPair.dist C) (fun z => |x z - y z|) := by
  intro ρ D x hx y hy S h T hr k hk hg hf E V
  have hm : QRS5P.RunMR T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H k :=
    QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x)
      (R := T.R) (cn := T.cn) (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L)
      hr.valid hr.start hr.hs hr.hA ρ.clock hr.hfd hr.hck k hk.le
  obtain ⟨a,d⟩ := floors (T := T₀) (L := L) (e := e) (c := c) (x := x) (y := y) hγ hx hy r k
  exact widths_priced (T := T) (Q := QPT2Cat.QuC e) (j := k) (V := V) (x := x) (y := y) (C := C) hγ h hC
    rfl rfl (initial_part ρ x y) hf hg.wf hm hg.grades a d E

end QAAligned

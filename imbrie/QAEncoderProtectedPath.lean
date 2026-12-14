import imbrie.QAEncoderProtectedRoster
import imbrie.QAEncoderProtectedPositive
import imbrie.QAEncoderProtectedObserve

/-! # The monitored path suffices for both kinds of radial displacement -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)
local notation "S₀" => QARadial.columns e B₀
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

local notation "V₀" => Local.windows Crec P L e
local notation "C₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "U₀" => Local.need C₀ J₀ V₀
local notation "R₀" => insideBuffer (L := L) (I1OpStep.tB τ) k

def Path (T : QUNv.TwoRun L) (V : ℕ → Finset (Fin L))
    (i N : ℕ) (H : Finset (Fin L)) (ε : ℝ) {κ : Type} (S : Finset κ)
    (site : κ → ℤ) (dv : κ → ℝ) : Prop :=
  ∃ Ψ : ℕ → QPGauge.Phase (MBL.Config L), ∀ j, i ≤ j → j < N →
    MFI.SupportedOn (prior T i j ∪ H) ((Ψ j).U : MBL.Op L) ∧
    Aligned (V j) (Ψ j) ε S site dv (T.rA j).Y (T.rB j).Y ∧
    Aligned (V j) (Ψ j) ε S site dv (T.zA j) (T.zB j)

variable {i : ℕ} {H : Finset (Fin L)}

theorem motion_of_path (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) {κ : Type} {S : Finset κ} {site : κ → ℤ} {dv : κ → ℝ} (hd : ∀ c, 0 ≤ dv c)
    (h : Path T₀ V₀ i J₀ H ε₀ S site dv) :
    Motion T₀ V₀ U₀ i J₀ H ε₀ (∑ c ∈ S, dv c) := by
  intro ok
  obtain ⟨hε,hε'⟩ := QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)
  have h1 := hε'.le.trans (QPConstEx.εb_le_half _)
  obtain ⟨Ψ,hΨ⟩ := h
  refine ⟨charge ε₀ S site dv,fun j _ => Ψ j,profile hε h1 hd,?_⟩
  intro j hi hj
  obtain ⟨hp,ha,hb⟩ := hΨ j hi hj
  obtain ⟨E,hE⟩ := aligned_to_actual hε h1 hd ha
  obtain ⟨F,hF⟩ := aligned_to_actual hε h1 hd hb
  refine ⟨⟨E,?_⟩,⟨F,?_⟩⟩
  · intro z hz
    have hg := (grades_here (x := x) (y := y) (L := L) (e := e) (r := r) hγ).ordinary j hi z.1
    exact ⟨Ψ j,hE.ord _ hz ((QPConstEx.aT_pos _).trans_le hg)⟩
  · intro ν hν
    refine ⟨hp,fun q hq _ => ?_⟩
    have hw := stock_window (y := y) hs hγ hr hx hj hν hq
    exact hF.pend ⟨q,Finset.subset_univ _,ok.nePA j hj q⟩ hw
      (pending_positive (y := y) (r := r) (x := x) (L := L) (e := e) (j := j) hγ q)

abbrev RadialPath (T : QUNv.TwoRun L) (V : ℕ → Finset (Fin L))
    (i N : ℕ) (H : Finset (Fin L)) (ε : ℝ) (S : Finset (QPT1Price.coords e)) (x y : QPT1Price.coords e → ℝ) :=
  Path T V i N H ε S (fun c => c.1.1) (fun c => |x c - y c|)

theorem free_path (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) {c : QPT1Price.coords e}
    (h : RadialPath T₀ V₀ 0 J₀ Finset.univ ε₀ {c} x y) :
    RunBudget T₀ V₀ U₀ 0 J₀ ε₀ |y c-x c| := by
  have hm := motion_of_path hs hγ hr hx (fun _ => abs_nonneg _) h
  rw [Finset.sum_singleton,abs_sub_comm] at hm
  exact all hs hγ hr hx hy hm

theorem birth_path (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀)
    (h : RadialPath T₀ V₀ (k+1) J₀ R₀ ε₀ S₀ x y) :
    HighBudget T₀ V₀ U₀ (k+1) J₀ R₀ ε₀ (∑ c ∈ S₀, |x c-y c|) :=
  high hs hγ hr hx hy (motion_of_path hs hγ hr hx (fun _ => abs_nonneg _) h)

end Prices
end QAProtected

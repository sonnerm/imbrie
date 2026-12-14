import imbrie.QATailNode
import imbrie.QATailBD

/-! # Projected activity in the strict interior comes from the chosen surviving row -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
  {r : QPT2Cat.KRow}

def InRow (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (τ : QPBXTC.CLEx L) (σ : QPBXT.SInfo L) (r : QPT2Cat.KRow) : Prop :=
  ∀ u ∈ QRM7.rootActP F γ L ω j i τ,
    Inner (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) (QRM7.repF F γ L ω j i) σ u →
    ∃ y ∈ QPBXTCCert.act r, QRM7.piS (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) (QRM7.repF F γ L ω j i) y = u

theorem active {o : Outer L} (hz : QPBXTC.CLEx.lEvalC τ ≠ 0)
    (he : τ = QFClsTrS.plugAll (o.top :: o.next :: fs) N)
    (hq : q = steps fs)
    (hv : QFClsTrS.plugAll fs N ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) (hp : Passive r N)
    (d : ∀ y : Fin L, Inner ρ₀ O₀ σ (QRM7.piS ρ₀ O₀ y.val) → Trail F γ ω L j i t τ σ q {y}) :
    InRow F γ ω L j i τ σ r := by
  subst τ
  intro u hu hin
  simp only [QRM7.rootActP] at hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  have hx' : ∃ a : Fin L, (a ∈ o.S ∧ o.z a ≠ o.w a) ∧ (a : ℕ) = x := by
    simpa [QFClsTrS.plugAll,Outer.top,QFClsTrS.Frame.plug] using hx
  obtain ⟨y,⟨hyS,hne⟩,rfl⟩ := hx'
  refine ⟨y.val,?_,rfl⟩
  by_contra hy
  have hf : ∀ f ∈ o.next :: fs, QFClsTrS.FrameBD {y} f := by
    intro f h
    rcases List.mem_cons.mp h with rfl|h
    · trivial
    · exact (d y hin).frames hq hv hc _ h
  have hb := QFClsTrP.bdTransport L {y} (o.next :: fs) N hf (hp y hy)
  exact hne (QFClsTrP.rootPassive L {y} o.ν o.a o.κ o.S o.z o.w (QFClsTrS.plugAll (o.next :: fs) N)
    o.n o.nums o.T o.u o.v o.as hz hb y (Finset.mem_singleton_self y) hyS)

end QATail

import imbrie.QATailRoot

/-! # A dephased principal forces visibility at the root -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
variable {C' : QPBXTCStop.CutFam F γ}

theorem root_sites (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hf : QPT2Cover.CapFail F γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F γ C' L ω j i t)
    {o : Outer L} (he : τ = QFClsTrS.plugAll (o.top :: fs) N)
    (y : Fin L) (hy : ρ₀ y.val ∈ QUY1Tree.rootCells T₀ ρ₀) : y ∈ o.S := by
  rw [he] at hτ
  unfold QPBXTCStop.ltYCx QPBXTC.texShellAtC QPBXTC.rootC at hτ
  simp only [QPBXTC.labelingsC,List.mem_flatMap,List.mem_map] at hτ
  obtain ⟨w,_,a,_,f,_,e⟩ := hτ
  simp only [QFClsTrS.plugAll,Outer.top,QFClsTrS.Frame.plug,QPBXTC.CLEx.shell.injEq] at e
  rw [← e.2.2.2.1]
  apply QPBXEncFNest.phys_sub_winS
  rw [QRM7.rootCells_eq_book h hf.1] at hy
  obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
  rw [QUY1Tree.rootCell, dite_eq_left y.isLt] at hzy
  rw [Partition.mem_phys]
  exact (Fin.ext hzy : z = (QPT2Cover.St F γ ω L j).part.cellOf y) ▸ hz

theorem see (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hf : QPT2Cover.CapFail F γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F γ C' L ω j i t) (hz : QPBXTC.CLEx.lEvalC τ ≠ 0)
    {o : Outer L} (he : τ = QFClsTrS.plugAll (o.top :: o.next :: fs) N)
    (hin : ∀ y ∈ K, Inside T₀ ρ₀ O₀ σ y)
    (hk : QFClsPin.dph K (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll fs N)) = 0) : QFClsR3S.RootSees F γ L ω j i τ σ := by
  have hs : K ⊆ o.S := fun y hy => root_sites h hf hτ he y (hin y hy).1
  have hb := QFClsTrP.killTransport L K [o.next] (QFClsTrS.plugAll fs N)
    (by intro f hf'; rw [List.mem_singleton.mp hf']; trivial) hk
  rw [he] at hz
  obtain ⟨y,hy,hne⟩ := QFClsTrP.rootActive L K o.ν o.a o.κ o.S o.z o.w
    (QFClsTrS.plugAll (o.next :: fs) N) o.n o.nums o.T o.u o.v o.as hz hs hb
  have ha : QRM7.piS ρ₀ O₀ (y.val : ℤ) ∈ QRM7.rootActP F γ L ω j i τ := by
    rw [he]
    exact QFClsAudit2.rootActP_of_site (hs hy) hne
  exact ⟨_,(hin y hy).2,Finset.mem_image.mpr ⟨_,(hin y hy).1,rfl⟩,Or.inl ha⟩

end QATail

import imbrie.QATailAvoid
import imbrie.QATailPassive
import imbrie.QAShellOccurrence
import imbrie.QUY1Tree
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QRM7

/-! # The common data on the way to a row, with both grade floors derived on the physical run -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QUY1Tree QPT2Cover QPBXTC QRM7

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => rootCell (St F γ ω L j)
local notation "O₀" => repF F γ L ω j i
variable {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool}

structure Trail (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) (σ : QPBXT.SInfo L) (q : List ℕ) (K : Finset (Fin L)) :
    Prop where
  legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) 1 QPConstEx.θT (19/20) QPConstEx.KT
  fail : CapFail F γ L ω j i t
  occ : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ
  exposed : (below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty
  nopre : ¬ psProj F γ L ω j i t τ σ
  small : QRM7.QCurrentTail.ECoef F γ L ω j i t τ σ
  sites : ∀ y ∈ K, Inner (rootCell (St F γ ω L j)) (repF F γ L ω j i) σ
    (projC (repF F γ L ω j i) (rootCell (St F γ ω L j) y.val))
  seed : 19/78 * (σ.grade : ℝ) ≤ ((F.Pr γ ω).a (σ.clock+1) : ℝ)
  gen : ∀ n, σ.clock < n → 19/78 * (σ.grade : ℝ) ≤ ((F.Pr γ ω).ashell n : ℝ)

section Canonical
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem trail {i : (St F₀ γ ω L j).ord.idx} {t : ShellIx (St F₀ γ ω L j).aIdx}
    (hγ : (F₀).InRange γ) (hf : CapFail F₀ γ L ω j i t)
    (hs : QRL6.ShO (QPBXTCLink.rootE F₀ γ L ω j i) [] q σ)
    (hne : (below (QPBXY.rootT F₀ γ L ω j i) (q ++ [0])).Nonempty)
    (hnp : ¬ psProj F₀ γ L ω j i t τ σ) (he : QRM7.QCurrentTail.ECoef F₀ γ L ω j i t τ σ)
    (hin : ∀ y ∈ K, Inner (rootCell (St F₀ γ ω L j)) (repF F₀ γ L ω j i) σ
      (projC (repF F₀ γ L ω j i) (rootCell (St F₀ γ ω L j) y.val))) :
    Trail F₀ γ ω L j i t τ σ q K := by
  have h := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hu := (QAShellOccurrence.sow_F3g hγ hf.1 hs).2.1
  refine ⟨h,hf,hs,hne,hnp,he,hin,schedule hu,?_⟩
  rintro (_|n) hn
  · omega
  have hu' : (σ.grade : ℝ) < QPConstEx.aT (σ.clock+2) := by exact_mod_cast hu
  have r : (10:ℝ) * QPConstEx.aT (σ.clock+2) ≤ 19 * QPConstEx.aT (σ.clock+1) := by
    exact_mod_cast (QPConstEx.aT_ratio_nat (σ.clock+1)).2
  have hl : (QPConstEx.aT (σ.clock+1) : ℝ) ≤ QPConstEx.aT (n+1) := by
    exact_mod_cast QPConstEx.aT_strictMono.monotone hn
  have hb : 19/20 * (QPConstEx.aT (n+1) : ℝ) ≤ ((F₀).Pr γ ω).ashell (n+1) := h.beta n
  linarith [Nat.cast_nonneg (α := ℝ) σ.grade]

end Canonical

theorem Trail.inside (d : Trail F γ ω L j i t τ σ q K) :
    ∀ y ∈ K, Inside T₀ ρ₀ O₀ σ y := by
  intro y hy
  obtain ⟨l,r,hl,hr,h1,h2⟩ := d.sites y hy
  exact between d.legal d.fail d.occ d.exposed ⟨l,l,hl,hl,le_rfl,le_rfl⟩
    ⟨r,r,hr,hr,le_rfl,le_rfl⟩ h1 h2

theorem Trail.gen_block (d : Trail F γ ω L j i t τ σ q K)
    {p : List ℕ} {e : CEx L} {n : ℕ} {a : CLEx L}
    (hg : Seed.Info (St F γ ω L j) T₀ p e ((F.Pr γ ω).ashell n))
    (hd : Disjoint (QRL6V2C.nodeLv T₀ q) (QRL6V2C.nodeLv T₀ p)) (hn : σ.clock < n)
    (ha : a ∈ labelingsC (stdPlanC cut) e) : QFClsPin.BlkD K (CLEx.lEvalC a) := by
  apply Seed.block (hg.sites cut _ ha)
  exact Finset.disjoint_left.mpr fun y hy hm =>
    avoid d.legal d.fail d.occ d.exposed d.small hg hd (d.gen n hn)
      (d.sites y hy) (Finset.mem_filter.mp hm).2

end QATail

import imbrie.QATailSeedPath
import imbrie.QATailSites
import imbrie.QATailOverlap
import imbrie.QAOrigin

/-! # The seed at every sibling word is passive in the projected interior -/
set_option autoImplicit false
noncomputable section
open MBL ImbrieModel PX

namespace QATail

variable {L : ℕ} {τ : QPBXTC.CLEx L} {fs : List (QFClsTrS.Frame L)}
variable {p : List ℕ}

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts}
    {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {K : Finset (Fin L)}
    {a : ℝ} {b : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin b → Finset (Fin L)} {u v : Fin b → Config L} {as : Fin b → QPBXTC.CLEx L}
    {r : Fin b} {N : QPBXTC.CLEx L} {after : List (QFClsTrS.Frame L)}
    {c m : ℕ} {cut : QPBXM.Note L → Bool} {X : QUBxTree.AT} {k : ℕ}
local notation "W" => QPBXTC.CLEx.word a S z w s b T u v (Function.update as r (QFClsTrS.plugAll after N))
local notation "Y" => QPBXY.rootT F γ L ω j i

theorem path_sites
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω)
    (ht : Seed.TF (Seed.Born F γ ω L j c m K) Y (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs W)))
    (hl : QUY1Tree.sub Y (steps fs ++ p ++ [k]) = some X)
    (hv : Valid (QPBXTC.stdPlanC cut) (QFClsTrS.plugAll fs W))
    : MFI.SupportedOn (QRM7.QCurrentTail.cellSites (QPT2Cover.St F γ ω L j) (QRM7.zcells F γ L ω j i (steps fs ++ [0]))) (QPBXTC.CLEx.lEvalC s) := by
  have ha : Aligned (Seed.Born F γ ω L j c m K) Y (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs W)) := .inl ht
  obtain ⟨y,hy,he,hyL⟩ := ha.path hl
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨d,sk,iv,x,ys,gs,rfl,hs,hw⟩ := in_word he hyL
  have hp : QUY1Tree.sub Y (steps fs ++ [0]) = some ys := QRL6V2CLink.sub_snoc hy rfl
  exact hw.sites (i := i) h hω _ hp cut s (subs (Valid.path hv)).1


variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {σ : QPBXT.SInfo L} {q : List ℕ}
local notation "ρ" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "Ω" => QRM7.repF F γ L ω j i

theorem passive_seed
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hf : QPT2Cover.CapFail F γ L ω j i t)
    (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
    (hne : (QUY1Tree.below Y (q ++ [0])).Nonempty)
    (hnp : ¬ QRM7.psProj F γ L ω j i t τ σ)
    (he : QRM7.QCurrentTail.ECoef F γ L ω j i t τ σ)
    (hm : 19/78 * (σ.grade : ℝ) ≤ ((F.Pr γ ω).a (σ.clock+1) : ℝ))
    (hsite : ∀ y ∈ K, Inner ρ Ω σ (QRM7.projC Ω (ρ y.val)))
    (hpos : q = steps fs ++ 1 :: p)
    (hv : QFClsTrS.plugAll fs W ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) :
    QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC s) := by
  have hin : ∀ y ∈ K, Inside Y ρ Ω σ y := by
    intro y hy
    obtain ⟨l,r,hl,hr,h1,h2⟩ := hsite y hy
    exact between h hf hs hne ⟨l,l,hl,hl,le_rfl,le_rfl⟩
      ⟨r,r,hr,hr,le_rfl,le_rfl⟩ h1 h2
  have ha : (F.Pr γ ω).a (σ.clock+1) ≤ (F.Pr γ ω).a (σ.clock+2) :=
    (SH.withRq_valid F.bp h.valid).a_mono.monotone (Nat.le_succ _)
  have ht := Seed.root h hf hnp hin ha
  rw [← forget _ _ _ hv] at ht
  obtain ⟨d,iv,x,pr,cs,g,hq,_⟩ := QAOrigin.origin F γ ω L hs hne
  have hl : QUY1Tree.sub Y (steps fs ++ (1 :: p) ++ [0]) = some pr := by
    rw [← hpos]
    exact QRL6V2CLink.sub_snoc hq rfl
  have hu := valid hv
  have supp := path_sites h hf.1 ht hl hu
  by_cases hd : Disjoint K (QRM7.QCurrentTail.cellSites (QPT2Cover.St F γ ω L j) (QRM7.zcells F γ L ω j i (steps fs ++ [0])))
  · exact Seed.block supp hd
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨coef,hb⟩ := path_seed h hf.1 le_rfl ht hl hu hc
  have h1 : ¬ q <+: steps fs ++ [0] := by
    simp [hpos, List.prefix_append_right_inj]
  have h2 : ¬ (steps fs ++ [0]) <+: q := by
    simp [hpos, List.prefix_append_right_inj]
  have small := sibling_small h hf hs hne he coef h1 h2 (Finset.mem_filter.mp hy').2 (hsite y hy)
  apply hb
  exact_mod_cast small.trans_le hm

theorem schedule {σ : QPBXT.SInfo L} (hu : σ.grade < QPConstEx.aT (σ.clock+2)) :
    19/78 * (σ.grade : ℝ) ≤ (QPConstEx.aT (σ.clock+1) : ℝ) := by
  have r : (10:ℝ) * QPConstEx.aT (σ.clock+2) ≤ 19 * QPConstEx.aT (σ.clock+1) := by
    exact_mod_cast (QPConstEx.aT_ratio_nat (σ.clock+1)).2
  have e : (σ.grade : ℝ) < QPConstEx.aT (σ.clock+2) := by exact_mod_cast hu
  linarith [Nat.cast_nonneg (α := ℝ) σ.grade]

end QATail

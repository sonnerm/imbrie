import imbrie.I1WAgree
import imbrie.PNH4
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.GFDefs

/-! # QPT1Def · package T1A: the Type I event `𝓔^I_{n,Q}` of MR §3 (I), and its locality

Round QA (2026-12-07), package T1A of `QP_workorder.md`. Log: `QP_T1A_log.md`.

**The event** (`machine_readout_run.md` §3 (I); `CP2_Event_Prices.md` (2.3); `cover_lemma.md` D5):
for a key `e = (a, lo, hi)` (collared box `box e = [lo, hi]`, residual box `Q = [lo + 1, hi]`) and a
grade `n`, `typeI F par' γ L e n` is the cylinder hull over `box e` of the set `baseI` of unit samples
`ω` for which there are a history `H` and a mask `μ` with

* `GFDefs.AdmC` for the completed run from the canonical start `fstartY` at `μ` (the paper's
  admissibility, `formal_run.md` Definition 2.4, with the run's own guard oracle);
* `ω ∈ 𝔇_μ`, i.e. `SB.mask (n γ) ω = μ` (`maskDom`);
* the birth tests (`BirthTestsIn`): every birth `β = (C, B, S)` of `H` whose box
  `Q_β = I1WRun.boxS` lies in `Q` passes `I1WAgree.GapOK` (every gap of every block of `K_β` is
  `≥ s_β = r_{Q_β} ε^{κ_B a}`) at the state of `𝔚_{H,μ} = FC.wRunPC` after its completed pass;
* a principal `g` of `𝔚_{H,μ}` selected (`Weak.sel`) at the step `j` with `a_{j+1} = a` (PX clock
  `j + 1`, the clock of the scale `a`), of grade `n`, whose residual box `RP.boxG` (read on the
  formal register of `𝔚`) is `Q`;
* labels `z ≠ z'` (configurations) equal on every cell off `Σ_g`, with
  `|𝔈(z) − 𝔈(z')| < t_n`, `𝔈 = PN.enear` (the near energy of `g`, CC D5's `E_near`),
  `t_n = 2√(C_dim n) ε^{κ n}` (`tI`).

All objects are functions of `(H, μ, ω)` and the fixed family (`F`, `par'`, `γ`, `L`): the run
`wRunPC` is a definition, the labels are configurations, `𝔈` reads the state of the run.

The parameters of `𝔚`: `W = ⟨F.Pr γ ω, F.par, F.bp, par'.ϑ⟩` (= `I1MRule.rW` with `ϑ = par'.ϑ`),
diagonalisation `F.D L`, numerics `F.n γ`, plus label `F.plus L`, origin `o = 0`; `par'` (the completed
split's cutoffs and the gate function) is a parameter of the event.

Proved here: `typeI_depOn` (locality: `cylHull_depOn`), and non-degeneracy facts
(`typeI_subset_unit`, `constSample_two_not_mem_typeI`, `typeI_ne_univ`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP QPCyl QPRun

namespace QPT1Def

/-- The Type I threshold `t_n = 2√(C_dim n) ε^{κ n}` (MR §3 (I)). -/
def tI (F : RuleFam) (γ : ℝ) (n : ℕ) : ℝ := 2 * Real.sqrt (F.Cdim * n) * (F.P γ).δ n

/-- The mask domain `𝔇_μ = {ω : the hard mask of ω is μ}` (`SB.mask`, the rule's mask). -/
def maskDom (nm : Birth.Stage.Numerics) (μ : ℤ → Bool) : Set Disorder := {ω | PX.SB.mask nm ω = μ}

/-- The parameters of the completed run at the sample `ω` (`I1MRule.rW` with `ϑ = par'.ϑ`). -/
def WT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (ω : Disorder) : I1WRun.WPar :=
  ⟨F.Pr γ ω, F.par, F.bp, par'.ϑ⟩

/-- **The completed formal run `𝔚_{H,μ}`** of the family at `(γ, L)` and the sample `ω`, from the
canonical start `fstartY` at the mask `μ` along the history `H` (`FC.wRunPC`). -/
def runT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) : ℕ → I1WRun.WSt L :=
  FC.wRunPC par' (WT F par' γ ω) (F.D L) (F.n γ) μ ω 0 (F.plus L) H

/-- The residual box `Q = [lo e + 1, hi e]` of a key, as a set of sites. -/
def resBox (e : CD.Key) : Finset ℤ := Finset.Icc (CD.lo e + 1) (CD.hi e)

/-- **The birth tests of the births inside `Q`**: every birth `q = (C, B, S)` of `H` at clock `j`
whose box `Q_β = boxS … S` (at the PX clock of the state after the completed pass) lies in `Q`
passes `GapOK` at that state of `𝔚_{H,μ}`. -/
def BirthTestsIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (e : CD.Key) : Prop :=
  ∀ j, ∀ q ∈ I1OpRun.birthsAt H j,
    (I1WRun.boxS F.bp (F.Pr γ ω) 0 L
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H j)).st.k q.2.2).sites ⊆ resBox e →
      I1WAgree.GapOK (WT F par' γ ω) ω 0
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H j)) q

/-- **The principal clause**: at the step `j` of the scale `a = a_{j+1}` of the key, a record `i`
selected in the state `X` of `𝔚` with grade `n`, residual box `RP.boxG = Q` (read on the formal
register `Fr` of `𝔚`), and two labels `u ≠ v`, equal on every cell off `Σ_g`, whose near energies
differ by less than `t_n`. -/
def PrincipalAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) {L : ℕ}
    (X : PX.State L) (Fr : PP.Reg) : Prop :=
  ∃ i ∈ Weak.sel (F.Pr γ ω) X, (X.ord.entry i).grade = n ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1 ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e ∧
    ∃ u v : Config L, u ≠ v ∧ (∀ c ∉ (X.ord.entry i).book, ∀ x ∈ X.part.cell c, u x = v x) ∧
      |PN.enear X i u - PN.enear X i v| < tI F γ n

/-- **The base of the Type I event** (MR §3 (I), the set inside `cyl_Q`). -/
def baseI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ ∃ (H : I1Hist.Hist) (μ : ℤ → Bool),
    GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H ∧
    ω ∈ maskDom (F.n γ) μ ∧
    BirthTestsIn F par' γ L ω μ H e ∧
    ∃ j, (F.P γ).a (j + 1) = CD.scale e ∧
      PrincipalAt F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F}

/-- **The Type I event** `𝓔^I_{n,Q} = cyl_{box e}(baseI)` (MR §3 (I)). -/
def typeI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    Set Disorder :=
  cylHull (CD.box e) (baseI F par' γ L e n)

/-! ## Locality -/

/-- **`typeI_local`**: the Type I event depends only on the blocks of `box e`. -/
theorem typeI_depOn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    DepOn (typeI F par' γ L e n) (CD.box e) :=
  cylHull_depOn _ _

/-- `typeI_local` in the form of the field of `QPLadder.SeedPrices`. -/
theorem typeI_local (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) :
    ∀ L e n, DepOn (typeI F par' γ L e n) (CD.box e) :=
  fun L e n => typeI_depOn F par' γ L e n

theorem baseI_subset_typeI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (n : ℕ) : baseI F par' γ L e n ⊆ typeI F par' γ L e n :=
  subset_cylHull _ _

/-! ## Non-degeneracy -/

/-- A member of the base has `lo e + 1 ≤ hi e`: the residual box `boxG = [lo e + 1, hi e]` is an
`Ival`, whose `lo ≤ hi`. -/
theorem lo_lt_hi_of_mem_baseI {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {n : ℕ} {ω : Disorder} (h : ω ∈ baseI F par' γ L e n) : CD.lo e + 1 ≤ CD.hi e := by
  obtain ⟨-, H, μ, -, -, -, j, -, i, -, -, hlo, hhi, -⟩ := h
  have : (boxG F.bp (F.Pr γ ω) 0 (runT F par' γ L ω μ H j).F (runT F par' γ L ω μ H j).Y.st i).lo
      ≤ (boxG F.bp (F.Pr γ ω) 0 (runT F par' γ L ω μ H j).F (runT F par' γ L ω μ H j).Y.st i).hi := by
    unfold Birth.Geometry.Ival.hi; omega
  omega

/-- **Every member of `typeI` has unit blocks on `box e`** (the base lies in the unit box): the
event misses the null member `𝓝_{box e}`. -/
theorem typeI_subset_unit (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (n : ℕ) : typeI F par' γ L e n ⊆ (nullEv (CD.box e))ᶜ := by
  rintro ω' ⟨ω, hω, he⟩ ⟨x, hx, hnu⟩
  apply hnu
  obtain ⟨e1, e2, e3⟩ := he x hx
  have hu := unitBox_blockUnit hω.1 x
  exact ⟨e1 ▸ hu.1, e2 ▸ hu.2.1, e3 ▸ hu.2.2⟩

/-- **`typeI` is never everything**: the sample with every coordinate `2` is not in it (if the
residual box is empty the event is empty; otherwise `lo e ∈ box e` and the block `lo e` is not
unit). -/
theorem constSample_two_not_mem_typeI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) : constSample 2 ∉ typeI F par' γ L e n := by
  intro hm
  obtain ⟨ω, hω, -⟩ := id hm
  have hle := lo_lt_hi_of_mem_baseI hω
  have hx : CD.lo e ∈ CD.box e := by
    unfold CD.box; rw [Finset.mem_Icc]; omega
  refine typeI_subset_unit F par' γ L e n hm ⟨CD.lo e, hx, ?_⟩
  rintro ⟨h, -, -⟩
  simp only [field, constSample] at h
  norm_num at h

theorem typeI_ne_univ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    typeI F par' γ L e n ≠ Set.univ := fun h =>
  constSample_two_not_mem_typeI F par' γ L e n (h ▸ Set.mem_univ _)

end QPT1Def

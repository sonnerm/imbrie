import imbrie.I1UBirth
import imbrie.I1WPrim
import imbrie.I1FRun

/-!
# I1TCover: a cover of `𝔚` by runs of the interface that births can carry (worker T5, A-1)

Sources: `I1WModel.CoversFin` (T1), `I1VModel.CoversX` (T3), `I1UStep.CoversRef` (T4) and the three
obstructions found there: `CoversFin` does not fix the reference of its runs
(`I1UStep.clauses_iff`, `I1VModel.coversFin_run_inexact`); `CoversRef` does not fix the cores'
`B`, `S`, `g`, `χ` that `Tmap` and the birth read; the promoted atoms of T3's pass step have support
`Λ` and tag `0`, which breaks (b6) at a later birth (`I1V_log.md` §4, caveat). Log:
`imbrie/I1T_log.md` §2.

**The cover** `CovT par Y F gt` of a state `Y` with its formal register `F` and gates `gt` (the data
of `I1WRun.WSt`): for every finite set of ordinary and pending records, a run `s` of the interface
such that
* its atoms are, in a duplicate-free order `ordA` of the non-table atoms of `Y`, images `imgA j`
  with the physical value of `j`, a support inside the physical sites of the booking of `j`
  (`supp`: what (b5), (b6) read), and images of two atoms equal only if their bookings are
  (`inj`: what makes the assignment of a birth a function of the image);
* its cores are **exactly** `coreList Y F gt`: for every core of the register meeting `Λ`, in register
  order, the interface core `⟨B ∩ Λ, S ∩ Λ, K^{ph}, g_B, χ_B⟩` with the physical table of `Y` with that
  core (`tabSum`) and the gates `gt` stored by `𝔚` (FR 5.2: "fixed at its birth and never recomputed");
* the chosen records are records of `s`, and `s.U = U`.

**The split agreement** `SplitAgree par Y F gt` (an INPUT, being proved by worker T6): the interface's
split `𝒯 = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵` over `coreList Y F gt` is, in physical values, the completed split
`smear` of `𝔚` with the units `coreUnits F gt`. It depends on the state, the register and the gates
only (not on a run): `Tmap par s = TmapL par (cores s)` (`Tmap_eq`).

**`TabCoh Y F`** ((X2) of RS 1.2 / TCoh for `𝔚`): every table has a nonempty core that is the clip of a
core of `F`; every core of `F` meeting `Λ` has a table; two tables with the same core are equal.

Lemmas: `D_of_covD` (the reference of the run is the physical reference of `Y`), `sum_tabSum`,
`tabSum_eq_single`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace I1TCover

open MBL PX PX.PW PX.RS I1WPrim I1FRun

variable {L : ℕ}

/-! ## Tables and the cores of the register -/

/-- `j` is a table with core `K`. -/
def IsTabOf (X : State L) (j : X.aIdx) (K : Finset (Fin L)) : Prop :=
  ∃ ρ, (X.atom j).kind = .table K ρ

/-- The physical table with core `K` (the sum over the tables with that core; one table under
`TabCoh`). -/
def tabSum (X : State L) (K : Finset (Fin L)) : Op L :=
  ∑ j ∈ univ.filter (fun j => IsTabOf X j K), I1OpPhys.phys X (X.atom j).op

/-- The interface core of a register core: `B ∩ Λ`, `S ∩ Λ`, the physical table, `g_B`, `χ_B`. -/
def coreOfReg (X : State L) (gt : PP.Iv → ℝ × ℝ) (Pc : PP.Core) : I1FRun.Core L :=
  ⟨clip L Pc.iv, clip L Pc.guard, tabSum X (clip L Pc.iv), (gt Pc.iv).2, (gt Pc.iv).1⟩

/-- The register cores that meet `Λ`. -/
def regIn (F : PP.Reg) : List PP.Core := F.cores.filter fun Pc => decide (clip L Pc.iv).Nonempty

/-- **The interface cores of `𝔚`**, in register order (= order of birth). -/
def coreList (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : List (I1FRun.Core L) :=
  (regIn (L := L) F).map (coreOfReg X gt)

/-- Current cores of a register are pairwise disjoint ((G1), `I1Geom.cores_disjoint`). -/
def RegDisj (F : PP.Reg) : Prop := F.cores.Pairwise fun P Q => ¬ P.iv.Meets Q.iv

/-- **(X2) for `𝔚`**: tables and the cores of the register meeting `Λ` correspond one to one. -/
structure TabCoh (X : State L) (F : PP.Reg) : Prop where
  reg : ∀ j K ρ, (X.atom j).kind = .table K ρ → K.Nonempty ∧ ∃ Pc ∈ F.cores, clip L Pc.iv = K
  ex : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ j, IsTabOf X j (clip L Pc.iv)
  uniq : ∀ j j' K, IsTabOf X j K → IsTabOf X j' K → j = j'

/-! ## The split -/

/-- The free sites of a list of interface cores. -/
def freeL (cl : List (I1FRun.Core L)) : Finset (Fin L) := univ.filter fun i => ∀ P ∈ cl, i ∉ P.B

/-- The interface's split over a list of cores (`I1FRun.Tmap` reads only the cores). -/
def TmapL (par : I1FRun.Params) (cl : List (I1FRun.Core L)) (W : Op L) : Op L :=
  Tlist par cl (I1FTens.pinch (freeL cl) W)

theorem Tmap_eq (par : I1FRun.Params) (s : St L) : Tmap par s = TmapL par (cores s) := rfl

/-- **The split agreement** (input of worker T6): the interface's split over the cores of `𝔚` is the
completed split of `𝔚` in physical values, for every operator. -/
def SplitAgree (par : I1FRun.Params) (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ W : Op L, TmapL par (coreList Y.st F gt) (I1OpPhys.phys Y.st W) =
    I1OpPhys.phys Y.st (smear (coreUnits F gt) W)

/-! ## The cover -/

/-- **The data of a cover** of `Y` (with register `F`, gates `gt`) for the records `I`, `Q`. -/
structure CovD (par : I1FRun.Params) (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (I : Finset Y.st.ord.idx) (Q : Finset Y.st.pend.idx) (s : St L) (ordA : List Y.st.aIdx)
    (imgA : Y.st.aIdx → I1FRun.Atom L) : Prop where
  run : I1FRun.Run par s
  atoms : atoms s = ordA.map imgA
  nodup : ordA.Nodup
  memA : ∀ j, j ∈ ordA ↔ ¬ (Y.st.atom j).IsTable
  val : ∀ j ∈ ordA, (imgA j).val = I1OpPhys.phys Y.st (Y.st.atom j).op
  supp : ∀ j ∈ ordA, (imgA j).supp ⊆ Y.st.part.phys (Y.st.atom j).book
  inj : ∀ j ∈ ordA, ∀ j' ∈ ordA, imgA j = imgA j' → (Y.st.atom j).book = (Y.st.atom j').book
  cores : cores s = coreList Y.st F gt
  recO : ∀ i ∈ I, I1OpPhys.phys Y.st (Y.st.ord.entry i).op ∈ s.recs
  recP : ∀ q ∈ Q, I1OpPhys.phys Y.st (Y.st.pend.entry q).op ∈ s.recs
  U : s.U = (Y.st.U : Op L)

/-- **The cover of `𝔚` at one state** (A-1): every finite set of records is covered by an interface
run with the exact reference (`CovD`). -/
def CovT (par : I1FRun.Params) (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ (I : Finset Y.st.ord.idx) (Q : Finset Y.st.pend.idx),
    ∃ (s : St L) (ordA : List Y.st.aIdx) (imgA : Y.st.aIdx → I1FRun.Atom L), CovD par Y F gt I Q s ordA imgA

/-! ## Sums over tables -/

theorem isTabOf_K {X : State L} {j : X.aIdx} {K K' : Finset (Fin L)} (h : IsTabOf X j K)
    (h' : IsTabOf X j K') : K = K' := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨ρ', hρ'⟩ := h'
  rw [hρ] at hρ'
  cases hρ'
  rfl

theorem isTable_of_isTabOf {X : State L} {j : X.aIdx} {K : Finset (Fin L)} (h : IsTabOf X j K) :
    (X.atom j).IsTable := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨K, ρ, hρ⟩

theorem tabSum_eq_single {X : State L} {j : X.aIdx} {K : Finset (Fin L)} (h : IsTabOf X j K)
    (hu : ∀ j', IsTabOf X j' K → j' = j) :
    tabSum X K = I1OpPhys.phys X (X.atom j).op := by
  unfold tabSum
  have e : univ.filter (fun j' => IsTabOf X j' K) = {j} := by
    ext j'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu j', fun e => e ▸ h⟩
  rw [e, sum_singleton]

theorem clip_ne_of_not_meets {P Q : PP.Core} (hm : ¬ P.iv.Meets Q.iv) (hP : (clip L P.iv).Nonempty) :
    clip L P.iv ≠ clip L Q.iv := by
  intro e
  obtain ⟨i, hi⟩ := hP
  have hd := I1UBirth.disjoint_clip (L := L) hm
  exact Finset.disjoint_left.mp hd hi (e ▸ hi)

/-- **The tables of a list of register cores**: the sum of their physical tables is the sum over the
tables whose core is the clip of one of them (cores pairwise disjoint and meeting `Λ`). -/
theorem sum_tabSum (X : State L) : ∀ (l : List PP.Core),
    l.Pairwise (fun P Q => ¬ P.iv.Meets Q.iv) → (∀ Pc ∈ l, (clip L Pc.iv).Nonempty) →
    (l.map fun Pc => tabSum X (clip L Pc.iv)).sum =
      ∑ j ∈ univ.filter (fun j => ∃ Pc ∈ l, IsTabOf X j (clip L Pc.iv)),
        I1OpPhys.phys X (X.atom j).op := by
  intro l
  induction l with
  | nil =>
    intro _ _
    simp
  | cons Pc l ih =>
    intro hp hne
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.sum_cons, ih hp.2 fun Q hQ => hne Q (List.mem_cons_of_mem _ hQ)]
    have hsplit : univ.filter (fun j => ∃ Q ∈ Pc :: l, IsTabOf X j (clip L Q.iv)) =
        univ.filter (fun j => IsTabOf X j (clip L Pc.iv)) ∪
          univ.filter (fun j => ∃ Q ∈ l, IsTabOf X j (clip L Q.iv)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, List.mem_cons, exists_eq_or_imp]
    have hdis : Disjoint (univ.filter (fun j => IsTabOf X j (clip L Pc.iv)))
        (univ.filter (fun j => ∃ Q ∈ l, IsTabOf X j (clip L Q.iv))) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      obtain ⟨Q, hQ, h2⟩ := h2
      exact clip_ne_of_not_meets (hp.1 Q hQ) (hne Pc List.mem_cons_self) (isTabOf_K h1 h2)
    rw [hsplit, sum_union hdis]
    rfl

/-- Every core of the register meeting `Λ` is in `regIn`. -/
theorem mem_regIn {F : PP.Reg} {Pc : PP.Core} : Pc ∈ regIn (L := L) F ↔
    Pc ∈ F.cores ∧ (clip L Pc.iv).Nonempty := by
  unfold regIn
  rw [List.mem_filter, decide_eq_true_iff]

theorem regIn_pairwise {F : PP.Reg} (h : RegDisj F) :
    (regIn (L := L) F).Pairwise (fun P Q => ¬ P.iv.Meets Q.iv) :=
  h.filter _

/-- **Under `TabCoh` the reference of a covering run is the physical reference** `S^*DS`. -/
theorem D_of_covD {par : I1FRun.Params} {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {I : Finset Y.st.ord.idx} {Q : Finset Y.st.pend.idx} {s : St L} {ordA : List Y.st.aIdx}
    {imgA : Y.st.aIdx → I1FRun.Atom L} (h : CovD par Y F gt I Q s ordA imgA) (hT : TabCoh Y.st F)
    (hR : RegDisj F) : I1FRun.D s = I1OpPhys.phys Y.st Y.st.D := by
  unfold I1FRun.D
  rw [h.atoms, h.cores, List.map_map]
  have e1 : (ordA.map (Atom.val ∘ imgA)).sum =
      ∑ j ∈ univ.filter (fun j => ¬ (Y.st.atom j).IsTable), I1OpPhys.phys Y.st (Y.st.atom j).op := by
    have e : ordA.map (Atom.val ∘ imgA) = ordA.map fun j => I1OpPhys.phys Y.st (Y.st.atom j).op :=
      List.map_congr_left fun j hj => h.val j hj
    rw [e, ← List.sum_toFinset _ h.nodup]
    congr 1
    ext j
    simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
    exact h.memA j
  have e2 : ((coreList Y.st F gt).map Core.K).sum =
      ∑ j ∈ univ.filter (fun j => (Y.st.atom j).IsTable), I1OpPhys.phys Y.st (Y.st.atom j).op := by
    unfold coreList
    rw [List.map_map]
    have e : (regIn (L := L) F).map (Core.K ∘ coreOfReg Y.st gt) =
        (regIn (L := L) F).map fun Pc => tabSum Y.st (clip L Pc.iv) := rfl
    rw [e, sum_tabSum Y.st _ (regIn_pairwise hR) fun Pc hPc => (mem_regIn.mp hPc).2]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨Pc, -, hj⟩
      exact isTable_of_isTabOf hj
    · rintro ⟨K, ρ, hK⟩
      obtain ⟨hne, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      refine ⟨Pc, mem_regIn.mpr ⟨hPc, hcl ▸ hne⟩, ρ, ?_⟩
      rw [hcl]
      exact hK
  rw [e1, e2, sum_filter_not_add_sum_filter]
  unfold PX.State.D I1OpPhys.phys
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The split of a covering run, under the split agreement. -/
theorem split_of_covD {par : I1FRun.Params} {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {I : Finset Y.st.ord.idx} {Q : Finset Y.st.pend.idx} {s : St L} {ordA : List Y.st.aIdx}
    {imgA : Y.st.aIdx → I1FRun.Atom L} (h : CovD par Y F gt I Q s ordA imgA) (hS : SplitAgree par Y F gt)
    (W : Op L) : Tmap par s (I1OpPhys.phys Y.st W) = I1OpPhys.phys Y.st (smear (coreUnits F gt) W) := by
  rw [Tmap_eq, h.cores]
  exact hS W

end I1TCover

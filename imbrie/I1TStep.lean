import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1FRun
import imbrie.I1TBirths
import imbrie.I1UGate
import imbrie.I1VCompose
import imbrie.I1TCover
import imbrie.I1TStepAux

/-!
# I1TStep: the birth step of the cover of `𝔚` (worker T5, A-1)

Sources: `I1OpStep.opStep` (the Lean step: all births of a clock committed on the state `Z` after the
completed pass), `I1FRun.Birth` / `Run.birth` (the interface births), `I1TBirths.run_applyL` (the
interface births of one clock in sequence); T3's `I1VFrame` / `I1VCompose` (`Atab_eq`, `S_out`,
`phys_out_table`, `phys_out_atom`, `phys_out_conj`, `commute_Tall`, `H4_of_sep`), T4's `I1UGate.b8_birth`
(clause (b8), Lemma Ctx with the frame) and `I1UBirth` ((b5), (b6) from bookings). Log:
`imbrie/I1T_log.md` §3.

**`StepH`** collects what the step reads, each a clause of the paper read on the state `Z` after the
completed pass of the clock (the register `F` before the commits, the births `bs`): (A0)–(A5) on the
register (`BS`, `apart`, `absorb`, `gsub`, `K3`, `regDisj`: from `I1Geom.Adm`, `I1TAdm`), (X2) for `𝔚`
(`tab`), the frame facts of T3 ((F-a), (F-c), (BL), (BS), (S1)), the supports of the reference ((J0),
(J2), (X2)), (A2) in RS's form (`A2`: the guard contains the bookings of the assigned atoms), (G4) with
Lemma SUP (`pendLoc`), finitely many nonzero assigned pending records (`pendFin`), (A3) (`gpos`), and
the frame split (H5) of T4 (`ctx`).

* **`covT_opStep`** (the birth step): `CovT` after the completed pass of a clock gives `CovT` after the
  births of the clock, with the register after the commits and the gates `setGates` stored by `𝔚`.
  The covering run is the old one followed by one interface `birth` per new table, in the order of
  the clock; its births satisfy (b1)–(b8) (`ok_birthT`); the new tables have exactly the Lean
  values (`K_birthT`: `K_B^{ph} = S^* K_B S` with `K_B = RS.birthOp`); the unassigned items keep their
  values ((S4), `phys_out_atom`); the cores are again `coreList` (register order); the records are
  carried (`phys_out_conj`).
* **`tabCoh_opStep`**: (X2) for `𝔚` through the step.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace I1TStep

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1WRun I1FRun I1TCover I1TStepAux

variable {L : ℕ}

/-! ## The hypotheses of the step -/

/-- **The register clauses of a clock** ((A0), (G1), (G2), (A2′), (K3) on the register `F` before the
commits and the births `bs`; all from `I1Geom.Adm`, see `I1TAdm`). -/
structure ClockH (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop where
  /-- (A0) `B ⊆ S` -/
  BS : ∀ q ∈ bs, q.2.1.Sub q.2.2
  /-- (G1) guards of one clock are disjoint (`I1Geom.guards_disjoint`) -/
  apart : ∀ i i' : Fin bs.length, i ≠ i' → ¬ (bs.get i).2.2.Meets (bs.get i').2.2
  /-- (G2) a core whose guard meets `B` lies in `B` (`I1Geom.core_of_guard_meets`) -/
  absorb : ∀ q ∈ bs, ∀ Pc ∈ F.cores, Pc.guard.Meets q.2.1 → Pc.iv.Sub q.2.1
  /-- (A2′) with (G1): a guard meeting `S` lies in `S` (`I1UBirth.guard_sub_of_meets`) -/
  gsub : ∀ q ∈ bs, ∀ Pc ∈ F.cores, Pc.guard.Meets q.2.2 → Pc.guard.Sub q.2.2
  /-- (K3) `K_P ⊆ S_P` -/
  K3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard
  /-- (G1) current cores are disjoint -/
  regDisj : RegDisj F

/-- **The hypotheses of the birth step** at the state `Z` after the completed pass of a clock, with the
register `F` before the commits and the births `bs` of the clock (configuration `c`). -/
structure StepH (W : WPar) (ω : Disorder) (o : ℤ) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop extends ClockH F bs where
  /-- (X2) for `𝔚` -/
  tab : TabCoh Z.st F
  /-- (F-a), (F-c), W12 at `Z` -/
  FA : I1VFrame.FA Z.st
  FC : I1VFrame.FC Z.st
  herm : I1WHerm.HermSt Z.st
  /-- T3's (BL), (BS), and (S1) -/
  loc : I1VFrame.BirthLoc W.P Z (cc (commitBs c F bs)) bs
  sep : I1VFrame.BirthSep W.P Z (cc (commitBs c F bs)) bs
  coarsen : I1VCompose.Coarsen Z (cc (commitBs c F bs))
  /-- the new cell of a birth is its guard ((G1): a stored cell) -/
  cellS : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
    clip L (I1VCompose.tS τ)
  /-- (J0), (J2): a bare or positive atom acts on the cells of its booking -/
  suppA : ∀ j, ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op
  /-- (X2): a table acts on the clip of its frozen guard -/
  suppT : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (Z.st.atom j).op
  /-- (A2) in RS's form: the guard contains the bookings of the assigned atoms -/
  A2 : ∀ τ : TIx L bs, asgSites Z (tB τ) ⊆ clip L (I1VCompose.tS τ)
  /-- (G4) with Lemma SUP (i): an assigned pending record acts inside `B` (physical values) -/
  pendLoc : ∀ (τ : TIx L bs) (q : Z.st.pend.idx), AsgPend W.P Z (tC τ) q →
    I1FTens.Loc (clip L (tB τ)) (I1OpPhys.phys Z.st (Z.st.pend.entry q).op)
  /-- finitely many nonzero assigned pending records (graded finiteness) -/
  pendFin : ∀ τ : TIx L bs, {q | AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0}.Finite
  /-- (A3) on `𝔇_μ`: `g_B > 0` -/
  gpos : ∀ τ : TIx L bs, 0 < gB W ω o L Z.st.k (I1VCompose.tS τ)
  /-- (H5) of T4: the frame splits at the birth -/
  ctx : ∀ τ : TIx L bs,
    I1UGate.CtxSplit (Z.st.S : Op L) (clip L (tB τ)) (clip L (I1VCompose.tS τ))

/-! ## Facts about one birth -/

theorem physO_add (X : State L) (A B : Op L) :
    I1OpPhys.phys X (A + B) = I1OpPhys.phys X A + I1OpPhys.phys X B := I1VFrame.phys_add X A B

theorem physO_sum {ι : Type*} (s : Finset ι) (X : State L) (f : ι → Op L) :
    I1OpPhys.phys X (∑ i ∈ s, f i) = ∑ i ∈ s, I1OpPhys.phys X (f i) := I1VFrame.phys_sum s X f

theorem asgAtom_table {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx} {K : Finset (Fin L)} {ρ : ℝ}
    (hK : (Z.st.atom j).kind = .table K ρ) : AsgAtom Z B j ↔ (K ∩ clip L B).Nonempty := by
  unfold AsgAtom
  rw [hK]

theorem asgAtom_of_book {Z : GState L} {B : PP.Iv} {j j' : Z.st.aIdx}
    (hj : ¬ (Z.st.atom j).IsTable) (hj' : ¬ (Z.st.atom j').IsTable)
    (hb : (Z.st.atom j).book = (Z.st.atom j').book) : AsgAtom Z B j ↔ AsgAtom Z B j' := by
  rw [I1UBirth.asgAtom_iff hj, I1UBirth.asgAtom_iff hj', hb]

/-- **The interface birth of a birth `τ` of the clock**, read on a cover `(ordA, imgA)` of `Z`: `B ∩ Λ`,
`S ∩ Λ`, `(g_B, χ_B)` of `𝔚` (`birthGate`), the assignment of RS G5 on the images, the assigned
nonzero pending records `pl τ` in physical values. -/
def birthT (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (ordA : List Z.st.aIdx) (imgA : Z.st.aIdx → I1FRun.Atom L) (pl : TIx L bs → List Z.st.pend.idx)
    (τ : TIx L bs) : Birth L :=
  ⟨clip L (tB τ), clip L (I1VCompose.tS τ), (birthGate W ω o Z (bs.get τ.1)).2,
    (birthGate W ω o Z (bs.get τ.1)).1,
    fun a => decide (∃ j ∈ ordA, imgA j = a ∧ AsgAtom Z (tB τ) j),
    (pl τ).map fun q => I1OpPhys.phys Z.st (Z.st.pend.entry q).op⟩

section OneBirth
variable {par : I1FRun.Params} {W : WPar} {ω : Disorder} {o : ℤ} {c : PP.StepCfg} {Z : GState L}
  {F : PP.Reg}
  {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {I : Finset Z.st.ord.idx}
  {Q : Finset Z.st.pend.idx} {s : St L} {ordA : List Z.st.aIdx} {imgA : Z.st.aIdx → I1FRun.Atom L}
  {pl : TIx L bs → List Z.st.pend.idx}

/-- The assignment of the image of an atom is the assignment of the atom. -/
theorem asg_birthT (hcov : CovD par Z F gt I Q s ordA imgA) (τ : TIx L bs) {j : Z.st.aIdx}
    (hj : j ∈ ordA) : (birthT W ω o Z ordA imgA pl τ).asg (imgA j) = true ↔ AsgAtom Z (tB τ) j := by
  show decide (∃ j' ∈ ordA, imgA j' = imgA j ∧ AsgAtom Z (tB τ) j') = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j', hj', he, ha⟩
    exact (asgAtom_of_book ((hcov.memA j').mp hj') ((hcov.memA j).mp hj)
      (hcov.inj j' hj' j hj he)).mp ha
  · intro ha
    exact ⟨j, hj, rfl, ha⟩

theorem sumA (hcov : CovD par Z F gt I Q s ordA imgA) (τ : TIx L bs) :
    (((atoms s).filter (birthT W ω o Z ordA imgA pl τ).asg).map I1FRun.Atom.val).sum =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z (tB τ) j ∧ ¬ (Z.st.atom j).IsTable),
        I1OpPhys.phys Z.st (Z.st.atom j).op := by
  rw [hcov.atoms, List.filter_map, List.map_map]
  have e1 : ordA.filter ((birthT W ω o Z ordA imgA pl τ).asg ∘ imgA) =
      ordA.filter (fun j => decide (AsgAtom Z (tB τ) j)) := by
    apply List.filter_congr
    intro j hj
    rw [Function.comp_apply]
    by_cases h : AsgAtom Z (tB τ) j
    · rw [(asg_birthT hcov τ hj).mpr h, decide_eq_true h]
    · rw [decide_eq_false h, Bool.eq_false_iff]
      exact fun h' => h ((asg_birthT hcov τ hj).mp h')
  rw [e1]
  have e2 : (ordA.filter (fun j => decide (AsgAtom Z (tB τ) j))).map (I1FRun.Atom.val ∘ imgA) =
      (ordA.filter (fun j => decide (AsgAtom Z (tB τ) j))).map
        (fun j => I1OpPhys.phys Z.st (Z.st.atom j).op) :=
    List.map_congr_left fun j hj => hcov.val j (List.mem_of_mem_filter hj)
  rw [e2, ← List.sum_toFinset _ (hcov.nodup.filter _)]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_univ, true_and]
  rw [hcov.memA j, and_comm]

theorem sumB (hcov : CovD par Z F gt I Q s ordA imgA) (hH : StepH W ω o c Z F bs)
    (τ : TIx L bs) :
    (((cores s).filter fun P => !decide (Disjoint P.S (clip L (tB τ)))).map I1FRun.Core.K).sum =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z (tB τ) j ∧ (Z.st.atom j).IsTable),
        I1OpPhys.phys Z.st (Z.st.atom j).op := by
  have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
  rw [hcov.cores]
  unfold coreList
  rw [List.filter_map, List.map_map]
  have e1 : ((regIn (L := L) F).filter ((fun P : I1FRun.Core L => !decide (Disjoint P.S (clip L (tB τ)))) ∘
      coreOfReg Z.st gt)).map (I1FRun.Core.K ∘ coreOfReg Z.st gt) =
      ((regIn (L := L) F).filter fun Pc => !decide (Disjoint (clip L Pc.guard) (clip L (tB τ)))).map
        fun Pc => tabSum Z.st (clip L Pc.iv) := rfl
  rw [e1, sum_tabSum Z.st _ ((regIn_pairwise hH.regDisj).filter _)
    fun Pc hPc => (mem_regIn.mp (List.mem_of_mem_filter hPc)).2]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨Pc, hPc, ρ, hρ⟩
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hPc
    obtain ⟨hPc1, hdis⟩ := hPc
    obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc1
    refine ⟨(asgAtom_table hρ).mpr ?_, ⟨_, ρ, hρ⟩⟩
    have hsub : Pc.iv.Sub (tB τ) := hH.absorb _ hq Pc hPcF (I1UBirth.meets_of_clip hdis)
    rw [Finset.inter_eq_left.mpr (clip_mono hsub)]
    exact hne
  · rintro ⟨ha, K, ρ, hK⟩
    obtain ⟨hne, Pc, hPcF, hcl⟩ := hH.tab.reg j K ρ hK
    refine ⟨Pc, ?_, ρ, hcl ▸ hK⟩
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨mem_regIn.mpr ⟨hPcF, hcl ▸ hne⟩, ?_⟩
    obtain ⟨i, hi⟩ := (asgAtom_table hK).mp ha
    rw [Finset.mem_inter] at hi
    rw [Finset.not_disjoint_iff]
    exact ⟨i, clip_mono (hH.K3 Pc hPcF) (hcl ▸ hi.1), hi.2⟩

theorem sumC (τ : TIx L bs) (hpl : (pl τ).Nodup ∧ ∀ q, q ∈ pl τ ↔
      AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0) :
    I1OpPhys.phys Z.st (∑' q, if AsgPend W.P Z (tC τ) q then (Z.st.pend.entry q).op else 0) =
      ((pl τ).map fun q => I1OpPhys.phys Z.st (Z.st.pend.entry q).op).sum := by
  rw [tsum_eq_sum (s := (pl τ).toFinset)]
  · rw [physO_sum, ← List.sum_toFinset _ hpl.1]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [List.mem_toFinset, hpl.2] at hq
    simp only [hq.1, ↓reduceIte]
  · intro q hq
    rw [List.mem_toFinset, hpl.2] at hq
    by_cases ha : AsgPend W.P Z (tC τ) q
    · simp only [ha, ↓reduceIte]
      by_contra h0
      exact hq ⟨ha, h0⟩
    · simp only [ha, ↓reduceIte]

/-- **The matrix of the interface birth is the physical birth matrix** `S^* K_B S`
(`K_B = RS.birthOp`: assigned atoms and tables, assigned pending records). -/
theorem K_birthT (hcov : CovD par Z F gt I Q s ordA imgA) (hH : StepH W ω o c Z F bs)
    (τ : TIx L bs) (hpl : (pl τ).Nodup ∧ ∀ q, q ∈ pl τ ↔
      AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0) :
    (birthT W ω o Z ordA imgA pl τ).K s = I1OpPhys.phys Z.st (birthOp W.P Z (tC τ) (tB τ)) := by
  unfold Birth.K
  rw [sumA hcov τ]
  have hB := sumB hcov hH τ
  have e1 : (birthT W ω o Z ordA imgA pl τ).B = clip L (tB τ) := rfl
  rw [e1, hB]
  unfold birthOp
  rw [physO_add, physO_sum, sumC τ hpl]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun j => AsgAtom Z (tB τ) j)
    (fun j => (Z.st.atom j).IsTable), Finset.filter_filter, Finset.filter_filter, add_comm]

/-- **The births of `𝔚` satisfy the side conditions of the interface** ((b1)–(b8)). -/
theorem ok_birthT (hϑ : par.ϑ = W.ϑ) (hcov : CovD par Z F gt I Q s ordA imgA)
    (hH : StepH W ω o c Z F bs) (τ : TIx L bs)
    (hpl : (pl τ).Nodup ∧ ∀ q, q ∈ pl τ ↔ AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0)
    (hQ : ∀ q ∈ pl τ, q ∈ Q) :
    (birthT W ω o Z ordA imgA pl τ).OK s par := by
  have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
  have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) := clip_mono (hH.BS _ hq)
  refine ⟨hBS, τ.2, hH.gpos τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (b3)
    intro P hP hd
    rw [hcov.cores] at hP
    unfold coreList at hP
    obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hPcF, -⟩ := mem_regIn.mp hPc
    have hm : Pc.guard.Meets (tB τ) := I1UBirth.meets_of_clip hd
    exact ⟨clip_mono (hH.absorb _ hq Pc hPcF hm),
      clip_mono (hH.gsub _ hq Pc hPcF (I1UBirth.meets_mono hm (hH.BS _ hq)))⟩
  · -- (b4)
    intro P hP hd
    rw [hcov.cores] at hP
    unfold coreList at hP
    obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hPcF, -⟩ := mem_regIn.mp hPc
    by_cases hm : Pc.guard.Meets (I1VCompose.tS τ)
    · exact Or.inl (Finset.subset_sdiff.mpr ⟨clip_mono (hH.gsub _ hq Pc hPcF hm), hd⟩)
    · exact Or.inr (I1UBirth.disjoint_clip hm)
  · -- (b5)
    intro a ha hasg
    obtain ⟨j, hj, he, hA⟩ := of_decide_eq_true hasg
    subst he
    refine (hcov.supp j hj).trans (Finset.Subset.trans ?_ (hH.A2 τ))
    intro i hi
    unfold asgSites
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA,
      (hcov.memA j).mp hj⟩, hi⟩
  · -- (b6)
    intro a ha hasg
    rw [hcov.atoms] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hn : ¬ AsgAtom Z (tB τ) j := fun hA => by
      rw [(asg_birthT hcov τ hj).mpr hA] at hasg
      exact Bool.noConfusion hasg
    rw [I1UBirth.asgAtom_iff ((hcov.memA j).mp hj)] at hn
    exact Finset.disjoint_of_subset_left (hcov.supp j hj) (I1UBirth.disjoint_phys hn)
  · -- (b7)
    intro R hR
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hR
    exact ⟨hcov.recP q (hQ q hq'), hH.pendLoc τ q ((hpl.2 q).mp hq').1⟩
  · -- (b8)
    have e : (birthT W ω o Z ordA imgA pl τ).core s =
        ⟨clip L (bs.get τ.1).2.1, clip L (bs.get τ.1).2.2,
          I1OpPhys.phys Z.st (birthOp W.P Z (bs.get τ.1).1 (bs.get τ.1).2.1),
          (birthGate W ω o Z (bs.get τ.1)).2, (birthGate W ω o Z (bs.get τ.1)).1⟩ := by
      rw [I1TBirths.core_def, K_birthT hcov hH τ hpl]
      rfl
    rw [e]
    have hKS : I1FTens.Loc (clip L (I1VCompose.tS τ)) (birthOp W.P Z (tC τ) (tB τ)) := by
      have h := (hH.loc τ).2
      rw [hH.cellS τ] at h
      exact h
    exact I1UGate.b8_birth par W hϑ ω o Z (bs.get τ.1) hBS (I1VFrame.birthOp_herm W.P Z hH.herm _ _)
      hKS (I1VCompose.H4_of_sep W.P Z _ bs hH.sep τ) (hH.ctx τ)

end OneBirth

/-! ## The step of a clock -/

section Main
variable {par : I1FRun.Params} {W : WPar} (D : Diag L) {ω : Disorder} {o : ℤ} {c : PP.StepCfg}
  {Z : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- The step datum of the clock (the births `bs` on `Z`, the register after the commits). -/
abbrev gS (W : WPar) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : GData Z :=
  stepData W.P D Z (cc (commitBs c F bs)) bs

theorem iv_meets_of_sub {I J K : PP.Iv} (h1 : I.Sub J) (h2 : I.Sub K) : J.Meets K := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have := I.le
  exact ⟨by omega, by omega⟩

theorem disj_S (hH : ClockH F bs) {τ τ' : TIx L bs} (hne : τ ≠ τ') :
    Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ')) :=
  I1UBirth.disjoint_clip (hH.apart τ.1 τ'.1 fun e => hne (Subtype.ext e))

theorem disj_B (hH : ClockH F bs) {τ τ' : TIx L bs} (hne : τ ≠ τ') :
    Disjoint (clip L (tB τ)) (clip L (tB τ')) :=
  Finset.disjoint_of_subset_left (clip_mono (hH.BS _ (List.get_mem _ _)))
    (Finset.disjoint_of_subset_right (clip_mono (hH.BS _ (List.get_mem _ _))) (disj_S hH hne))

theorem tB_eq_of_clip (hH : ClockH F bs) {τ τ' : TIx L bs}
    (h : clip L (tB τ) = clip L (tB τ')) : τ = τ' := by
  by_contra hne
  obtain ⟨i, hi⟩ := τ.2
  exact Finset.disjoint_left.mp (disj_B hH hne) hi (h ▸ hi)

theorem bs_notSub (hH : ClockH F bs) : bs.Pairwise (fun q q' => ¬ q.2.1.Sub q'.2.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hsub
  have h1 := hH.BS _ (List.getElem_mem hi)
  have h2 := hH.BS _ (List.getElem_mem hj)
  have hm : (bs.get ⟨i, hi⟩).2.2.Meets (bs.get ⟨j, hj⟩).2.2 :=
    iv_meets_of_sub h1 (I1VFrame.iv_sub_trans hsub h2)
  exact hH.apart ⟨i, hi⟩ ⟨j, hj⟩ (fun e => by simp [Fin.ext_iff] at e; omega) hm

theorem B_unique (hH : ClockH F bs) (τ : TIx L bs) :
    ∀ q' ∈ bs, q'.2.1 = (bs.get τ.1).2.1 → q' = bs.get τ.1 := by
  intro q' hq' he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq'
  by_cases hi : i = τ.1
  · rw [hi]
  · exfalso
    have h1 := hH.BS _ (List.get_mem bs i)
    have h2 := hH.BS _ (List.get_mem bs τ.1)
    rw [he] at h1
    exact hH.apart i τ.1 hi (iv_meets_of_sub h1 h2)

/-- `j` is assigned to no birth of the clock. -/
theorem asgA_none_iff (j : Z.st.aIdx) :
    (gS W D c Z F bs).asgA j = none ↔ ∀ τ : TIx L bs, ¬ AsgAtom Z (tB τ) j := by
  show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none ↔ _
  by_cases h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
  · simp only [h, ↓reduceDIte, true_iff]
    exact fun τ hτ => h ⟨τ, hτ⟩

/-- **An unassigned atom keeps its physical value** ((S4) from the supports: a bare or positive atom off
every `B`, a table whose guard misses every `B`). -/
theorem phys_inl (hH : StepH W ω o c Z F bs) (j : {j // (gS W D c Z F bs).asgA j = none}) :
    I1OpPhys.phys (gS W D c Z F bs).out.st ((gS W D c Z F bs).out.st.atom (.inl j)).op =
      I1OpPhys.phys Z.st (Z.st.atom j.1).op := by
  have hun := (asgA_none_iff D j.1).mp j.2
  refine I1VCompose.phys_out_atom W.P D Z _ bs hH.FA hH.loc hH.coarsen j ?_
  by_cases ht : (Z.st.atom j.1).IsTable
  · obtain ⟨K, ρ, hK⟩ := ht
    obtain ⟨hne, Pc, hPc, hcl⟩ := hH.tab.reg j.1 K ρ hK
    refine I1VCompose.commute_Tall W.P D Z _ bs (hH.FC j.1) (hH.suppT j.1 K ρ hK Pc hPc hcl) ?_
    intro τ
    by_contra hd
    have hsub : Pc.iv.Sub (tB τ) :=
      hH.absorb _ (List.get_mem _ _) Pc hPc (I1UBirth.meets_of_clip hd)
    apply hun τ
    rw [asgAtom_table hK, ← hcl, Finset.inter_eq_left.mpr (clip_mono hsub)]
    exact hcl ▸ hne
  · refine I1VCompose.commute_Tall W.P D Z _ bs (hH.FC j.1) (hH.suppA j.1 ht) ?_
    intro τ
    have h := hun τ
    rw [I1UBirth.asgAtom_iff ht] at h
    exact I1UBirth.disjoint_phys h

/-- A table of the state after the step with the core of a new birth is that birth's table. -/
theorem tab_new (hH : ClockH F bs) (τ : TIx L bs)
    (x : (gS W D c Z F bs).out.st.aIdx) (hx : IsTabOf (gS W D c Z F bs).out.st x (clip L (tB τ))) :
    x = .inr τ := by
  rcases x with ⟨j, h⟩ | τ'
  · exfalso
    obtain ⟨ρ, hρ⟩ := hx
    have hK : (Z.st.atom j).kind = .table (clip L (tB τ)) ρ := hρ
    exact (asgA_none_iff D j).mp h τ ((asgAtom_table hK).mpr (by
      rw [Finset.inter_self]; exact τ.2))
  · obtain ⟨ρ, hρ⟩ := hx
    have hK : AtomKind.table (clip L (tB τ')) ((gS W D c Z F bs).rho τ') =
        AtomKind.table (clip L (tB τ)) ρ := hρ
    rw [tB_eq_of_clip hH (AtomKind.table.inj hK).1]


/-- A register core meeting `Λ` survives the commits of the clock iff its guard misses every `B ∩ Λ`
of the clock ((G2), (K3)). -/
theorem keep_iff (hH : ClockH F bs) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F) :
    (∀ τ : TIx L bs, Disjoint (clip L Pc.guard) (clip L (tB τ))) ↔ ∀ q ∈ bs, ¬ Pc.iv.Sub q.2.1 := by
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  constructor
  · intro h q hq hsub
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    have hne' : (clip L (bs.get i).2.1).Nonempty := Finset.Nonempty.mono (clip_mono hsub) hne
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp (h ⟨i, hne'⟩) (clip_mono (hH.K3 Pc hPcF) hx) (clip_mono hsub hx)
  · intro h τ
    by_contra hd
    exact h _ (List.get_mem _ _) (hH.absorb _ (List.get_mem _ _) Pc hPcF (I1UBirth.meets_of_clip hd))

/-- **A surviving core keeps its interface core** (table value, guard, gates). -/
theorem coreOfReg_keep (hH : StepH W ω o c Z F bs) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F)
    (hk : ∀ τ : TIx L bs, Disjoint (clip L Pc.guard) (clip L (tB τ))) :
    coreOfReg (gS W D c Z F bs).out.st (setGates W ω o Z gt bs) Pc = coreOfReg Z.st gt Pc := by
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  have hsurv := (keep_iff hH.toClockH hPc).mp hk
  obtain ⟨j, hj⟩ := hH.tab.ex Pc hPcF hne
  have hun : (gS W D c Z F bs).asgA j = none := by
    rw [asgA_none_iff]
    intro τ ha
    obtain ⟨ρ, hρ⟩ := hj
    rw [asgAtom_table hρ] at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.mem_inter] at hi
    exact Finset.disjoint_left.mp (hk τ) (clip_mono (hH.K3 Pc hPcF) hi.1) hi.2
  have hj' : IsTabOf (gS W D c Z F bs).out.st (Sum.inl ⟨j, hun⟩) (clip L Pc.iv) := hj
  have hT' : tabSum (gS W D c Z F bs).out.st (clip L Pc.iv) = tabSum Z.st (clip L Pc.iv) := by
    rw [tabSum_eq_single hj (fun j' hj'' => hH.tab.uniq j' j _ hj'' hj)]
    rw [tabSum_eq_single hj' ?_]
    · exact phys_inl D hH ⟨j, hun⟩
    · intro x hx
      rcases x with ⟨j', h'⟩ | τ
      · have e : j' = j := hH.tab.uniq j' j _ hx hj
        subst e
        rfl
      · exfalso
        obtain ⟨ρ, hρ⟩ := hx
        have hK : AtomKind.table (clip L (tB τ)) ((gS W D c Z F bs).rho τ) =
            AtomKind.table (clip L Pc.iv) ρ := hρ
        have e := (AtomKind.table.inj hK).1
        obtain ⟨i, hi⟩ := hne
        exact Finset.disjoint_left.mp (hk τ) (clip_mono (hH.K3 Pc hPcF) hi) (e ▸ hi)
  have hg : setGates W ω o Z gt bs Pc.iv = gt Pc.iv := by
    refine setGates_apply W ω o Z bs gt Pc.iv fun q hq e => hsurv q hq ?_
    rw [e]
    exact ⟨le_rfl, le_rfl⟩
  unfold coreOfReg
  rw [hT', hg]

/-- **The new core of a birth is the interface birth's core.** -/
theorem coreOfReg_new {I : Finset Z.st.ord.idx} {Q : Finset Z.st.pend.idx} {s : St L}
    {ordA : List Z.st.aIdx} {imgA : Z.st.aIdx → I1FRun.Atom L} {pl : TIx L bs → List Z.st.pend.idx}
    (hcov : CovD par Z F gt I Q s ordA imgA) (hH : StepH W ω o c Z F bs) (τ : TIx L bs)
    (hpl : (pl τ).Nodup ∧ ∀ q, q ∈ pl τ ↔ AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0) :
    coreOfReg (gS W D c Z F bs).out.st (setGates W ω o Z gt bs) (newCore c (bs.get τ.1)) =
      (birthT W ω o Z ordA imgA pl τ).core s := by
  have hT : tabSum (gS W D c Z F bs).out.st (clip L (tB τ)) =
      I1OpPhys.phys Z.st (birthOp W.P Z (tC τ) (tB τ)) := by
    rw [tabSum_eq_single (j := Sum.inr τ) ⟨_, rfl⟩ (fun x hx => tab_new D hH.toClockH τ x hx)]
    have h1 := I1VCompose.phys_out_table W.P D Z (cc (commitBs c F bs)) bs hH.FA hH.loc hH.coarsen τ
    rw [I1VFrame.Atab_eq W.P D Z _ bs hH.sep τ] at h1
    exact h1
  have hg : setGates W ω o Z gt bs (bs.get τ.1).2.1 = birthGate W ω o Z (bs.get τ.1) :=
    setGates_at W ω o Z bs gt _ (List.get_mem _ _) (B_unique hH.toClockH τ)
  rw [I1TBirths.core_def, K_birthT hcov hH τ hpl]
  show (⟨clip L (bs.get τ.1).2.1, clip L (bs.get τ.1).2.2,
      tabSum (gS W D c Z F bs).out.st (clip L (bs.get τ.1).2.1),
      (setGates W ω o Z gt bs (bs.get τ.1).2.1).2, (setGates W ω o Z gt bs (bs.get τ.1).2.1).1⟩ :
      I1FRun.Core L) = _
  rw [hg]
  have hT2 : tabSum (gS W D c Z F bs).out.st (clip L (bs.get τ.1).2.1) =
      I1OpPhys.phys Z.st (birthOp W.P Z (tC τ) (tB τ)) := hT
  rw [hT2]
  rfl

/-- **The cores after the births**: the interface's (survivors, then the new cores in the order of the
clock) are `coreList` of the state after the step (register order). -/
theorem cores_after {I : Finset Z.st.ord.idx} {Q : Finset Z.st.pend.idx} {s : St L}
    {ordA : List Z.st.aIdx} {imgA : Z.st.aIdx → I1FRun.Atom L} {pl : TIx L bs → List Z.st.pend.idx}
    (hcov : CovD par Z F gt I Q s ordA imgA) (hH : StepH W ω o c Z F bs)
    (hpl : ∀ τ, (pl τ).Nodup ∧ ∀ q, q ∈ pl τ ↔ AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0) :
    (cores s).filter (fun P => ((tixList bs).map (birthT W ω o Z ordA imgA pl)).all
        fun b => decide (Disjoint P.S b.B)) ++
      ((tixList bs).map (birthT W ω o Z ordA imgA pl)).map (fun b => b.core s) =
    coreList (gS W D c Z F bs).out.st (cc (commitBs c F bs)) (setGates W ω o Z gt bs) := by
  have e0 : coreList (gS W D c Z F bs).out.st (cc (commitBs c F bs)) (setGates W ω o Z gt bs) =
      ((commitBs c F bs).cores.filter fun Pc => decide (clip L Pc.iv).Nonempty).map
        (coreOfReg (gS W D c Z F bs).out.st (setGates W ω o Z gt bs)) := rfl
  rw [e0, commitBs_cores c bs F (bs_notSub hH.toClockH), List.filter_append, List.map_append, hcov.cores]
  congr 1
  · -- the survivors
    unfold coreList regIn
    rw [List.filter_map, List.filter_filter, List.filter_filter]
    have e1 : F.cores.filter (fun Pc => ((fun P : I1FRun.Core L =>
        ((tixList bs).map (birthT W ω o Z ordA imgA pl)).all fun b => decide (Disjoint P.S b.B)) ∘
          coreOfReg Z.st gt) Pc && decide (clip L Pc.iv).Nonempty) =
        F.cores.filter (fun Pc => decide (clip L Pc.iv).Nonempty &&
          (bs.all fun q => !decide (Pc.iv.Sub q.2.1))) := by
      apply List.filter_congr
      intro Pc hPcF
      by_cases hne : (clip L Pc.iv).Nonempty
      · have hPc : Pc ∈ regIn (L := L) F := mem_regIn.mpr ⟨hPcF, hne⟩
        rw [decide_eq_true hne, Bool.and_true, Bool.true_and]
        rw [Bool.eq_iff_iff, Function.comp_apply, List.all_map, List.all_eq_true, List.all_eq_true]
        have h1 : (∀ τ ∈ tixList bs, ((fun b : Birth L => decide (Disjoint (coreOfReg Z.st gt Pc).S b.B)) ∘
            birthT W ω o Z ordA imgA pl) τ = true) ↔
            ∀ τ : TIx L bs, Disjoint (clip L Pc.guard) (clip L (tB τ)) := by
          constructor
          · intro h τ
            exact of_decide_eq_true (h τ (mem_tixList τ))
          · intro h τ _
            exact decide_eq_true (h τ)
        rw [h1, keep_iff hH.toClockH hPc]
        constructor
        · intro h q hq
          rw [Bool.not_eq_true', decide_eq_false_iff_not]
          exact h q hq
        · intro h q hq
          have := h q hq
          rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
          exact this
      · rw [decide_eq_false hne, Bool.and_false, Bool.false_and]
    rw [e1]
    have e2 : F.cores.filter (fun Pc => decide (clip L Pc.iv).Nonempty &&
        (bs.all fun q => !decide (Pc.iv.Sub q.2.1))) =
        (F.cores.filter fun Pc => decide (clip L Pc.iv).Nonempty).filter
          (fun Pc => bs.all fun q => !decide (Pc.iv.Sub q.2.1)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro Pc _
      rw [Bool.and_comm]
    rw [e2]
    refine (List.map_congr_left fun Pc hPc => ?_).symm
    rw [List.mem_filter] at hPc
    have hPc' : Pc ∈ regIn (L := L) F := hPc.1
    have hsurv : ∀ q ∈ bs, ¬ Pc.iv.Sub q.2.1 := by
      intro q hq
      have := (List.all_eq_true.mp hPc.2) q hq
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    exact coreOfReg_keep D hH hPc' ((keep_iff hH.toClockH hPc').mpr hsurv)
  · -- the new cores
    rw [List.filter_map, List.map_map, List.map_map]
    have e4 := map_tixList (L := L) bs
      (coreOfReg (gS W D c Z F bs).out.st (setGates W ω o Z gt bs) ∘ newCore c)
    have e5 : (fun q : PP.Iv × PP.Iv × PP.Iv => decide (clip L q.2.1).Nonempty) =
        ((fun Pc : PP.Core => decide (clip L Pc.iv).Nonempty) ∘ newCore c) := rfl
    rw [← e5, ← e4]
    exact List.map_congr_left fun τ _ => (coreOfReg_new D hcov hH τ (hpl τ)).symm


/-- The image map of the cover after the step. -/
def imgAfter {Z : GState L} (g : GData Z) (imgA : Z.st.aIdx → I1FRun.Atom L) :
    {j // g.asgA j = none} ⊕ g.tIdx → I1FRun.Atom L :=
  Sum.elim (fun j => imgA j.1) (fun _ => ⟨0, ∅, false, 0⟩)

/-- The order of the atoms after the step: the unassigned old atoms in their order. -/
def ordAfter {Z : GState L} (g : GData Z) (ordA : List Z.st.aIdx) :
    List ({j // g.asgA j = none} ⊕ g.tIdx) :=
  ordA.filterMap fun j => if h : g.asgA j = none then some (Sum.inl ⟨j, h⟩) else none

theorem mem_ordAfter {Z : GState L} {g : GData Z} {ordA : List Z.st.aIdx}
    {x : {j // g.asgA j = none} ⊕ g.tIdx} :
    x ∈ ordAfter g ordA ↔ ∃ j, ∃ h : g.asgA j = none, j ∈ ordA ∧ x = Sum.inl ⟨j, h⟩ := by
  unfold ordAfter
  refine List.mem_filterMap.trans ?_
  constructor
  · rintro ⟨j, hj, he⟩
    by_cases h : g.asgA j = none
    · simp only [h, ↓reduceDIte, Option.some.injEq] at he
      exact ⟨j, h, hj, he.symm⟩
    · simp only [h, ↓reduceDIte, reduceCtorEq] at he
  · rintro ⟨j, h, hj, rfl⟩
    exact ⟨j, hj, by simp only [h, ↓reduceDIte]⟩

theorem ordAfter_spec {Z : GState L} (g : GData Z) (a : Z.st.aIdx)
    (b : {j // g.asgA j = none} ⊕ g.tIdx)
    (hb : b ∈ (if h : g.asgA a = none then some (Sum.inl ⟨a, h⟩ : {j // g.asgA j = none} ⊕ g.tIdx)
      else none)) : ∃ h, b = Sum.inl ⟨a, h⟩ := by
  split_ifs at hb with h
  · exact ⟨h, (Option.mem_some_iff.mp hb).symm⟩
  · exact absurd hb (by simp)

theorem ordAfter_nodup {Z : GState L} (g : GData Z) {ordA : List Z.st.aIdx} (h : ordA.Nodup) :
    (ordAfter g ordA).Nodup := by
  refine List.Nodup.filterMap ?_ h
  intro a a' b hb hb'
  obtain ⟨ha, rfl⟩ := ordAfter_spec g a b hb
  obtain ⟨ha', he⟩ := ordAfter_spec g a' _ hb'
  have := congrArg Subtype.val (Sum.inl.inj he)
  exact this

theorem map_filterMap_dite {α β γ : Type*} (p : α → Prop) [DecidablePred p] (mk : ∀ a, p a → β)
    (f : β → γ) (g : α → γ) (hfg : ∀ a h, f (mk a h) = g a) :
    ∀ l : List α, (l.filterMap fun a => if h : p a then some (mk a h) else none).map f =
      (l.filter fun a => decide (p a)).map g := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp only [List.filterMap_cons, h, ↓reduceDIte, List.map_cons, ih, List.filter_cons,
        decide_true, ↓reduceIte, hfg]
    · simp only [List.filterMap_cons, h, ↓reduceDIte, ih, List.filter_cons, decide_false,
        Bool.false_eq_true, ↓reduceIte]

theorem map_ordAfter {Z : GState L} (g : GData Z) (imgA : Z.st.aIdx → I1FRun.Atom L)
    (ordA : List Z.st.aIdx) : (ordAfter g ordA).map (imgAfter g imgA) =
      (ordA.filter fun j => decide (g.asgA j = none)).map imgA := by
  unfold ordAfter
  exact @map_filterMap_dite _ _ _ (fun j : Z.st.aIdx => g.asgA j = none)
    (fun j => (g.asgA j).decidableEqNone)
    (fun j h => (Sum.inl ⟨j, h⟩ : {j // g.asgA j = none} ⊕ g.tIdx)) (imgAfter g imgA) imgA
    (fun _ _ => rfl) ordA

/-- **The birth step of the cover of `𝔚`** (A-1). If the state `Z` after the completed pass of a clock is
covered (with the register `F` and the gates `gt` before the commits) and the births `bs` of the clock
satisfy `StepH`, the state after the births is covered, with the register after the commits and the
gates stored by `𝔚` (`setGates`). -/
theorem covT_opStep (hϑ : par.ϑ = W.ϑ) (hC : CovT par Z F gt) (hH : StepH W ω o c Z F bs) :
    CovT par (opStep W.P D c Z F bs).1 (opStep W.P D c Z F bs).2 (setGates W ω o Z gt bs) := by
  show CovT par (gS W D c Z F bs).out (cc (commitBs c F bs)) (setGates W ω o Z gt bs)
  intro I' Q'
  let pl : TIx L bs → List Z.st.pend.idx := fun τ => (hH.pendFin τ).toFinset.toList
  have hpl : ∀ τ, (pl τ).Nodup ∧
      ∀ q, q ∈ pl τ ↔ AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0 := by
    intro τ
    refine ⟨Finset.nodup_toList _, fun q => ?_⟩
    simp only [pl, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact Iff.rfl
  let I0 : Finset Z.st.ord.idx :=
    I'.biUnion (Sum.elim (fun i => ({i} : Finset Z.st.ord.idx)) (fun _ => ∅))
  let Q0 : Finset Z.st.pend.idx :=
    I'.biUnion (Sum.elim (fun _ => (∅ : Finset Z.st.pend.idx)) (fun q => {q.1})) ∪
      Q'.image (fun q => q.1) ∪ Finset.univ.biUnion (fun τ => (pl τ).toFinset)
  obtain ⟨s, ordA, imgA, hcov⟩ := hC I0 Q0
  have hQ : ∀ τ, ∀ q ∈ pl τ, q ∈ Q0 := fun τ q hq =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, List.mem_toFinset.mpr hq⟩)
  obtain ⟨hrun, hatoms, hcores, hrecs, -, hU⟩ :=
    I1TBirths.run_applyL ((tixList bs).map (birthT W ω o Z ordA imgA pl)) s hcov.run
    (fun b hb => by
      obtain ⟨τ, -, rfl⟩ := List.mem_map.mp hb
      exact ok_birthT hϑ hcov hH τ (hpl τ) (hQ τ))
    (pairwise_of_ne (tixList_nodup bs) _ fun τ τ' hne => disj_S hH.toClockH hne)
    (pairwise_of_ne (tixList_nodup bs) _ fun τ τ' hne a ha h' => by
      rw [hcov.atoms] at ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [Bool.eq_false_iff]
      intro h
      exact hne (hH.sep.asgA τ τ' j ((asg_birthT hcov τ hj).mp h) ((asg_birthT hcov τ' hj).mp h')))
  refine ⟨I1TBirths.applyL ((tixList bs).map (birthT W ω o Z ordA imgA pl)) s,
    ordAfter (gS W D c Z F bs) ordA, imgAfter (gS W D c Z F bs) imgA,
    ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- atoms
    rw [hatoms, hcov.atoms, List.filter_map]
    refine Eq.trans ?_ (map_ordAfter (gS W D c Z F bs) imgA ordA).symm
    congr 1
    apply List.filter_congr
    intro j hj
    rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_iff, asgA_none_iff, List.all_map,
      List.all_eq_true]
    constructor
    · intro h τ hA
      have h1 := h τ (mem_tixList τ)
      rw [Function.comp_apply, Bool.not_eq_true'] at h1
      rw [(asg_birthT hcov τ hj).mpr hA] at h1
      exact Bool.noConfusion h1
    · intro h τ _
      rw [Function.comp_apply, Bool.not_eq_true', Bool.eq_false_iff]
      exact fun h1 => h τ ((asg_birthT hcov τ hj).mp h1)
  · -- nodup
    exact ordAfter_nodup (gS W D c Z F bs) hcov.nodup
  · -- the atoms are exactly the non-table atoms
    intro x
    refine (mem_ordAfter (g := gS W D c Z F bs) (ordA := ordA) (x := x)).trans ?_
    rcases x with ⟨j, h⟩ | τ
    · constructor
      · rintro ⟨j', h', hj', he⟩
        cases he
        exact (hcov.memA j).mp hj'
      · intro ht
        exact ⟨j, h, (hcov.memA j).mpr ht, rfl⟩
    · constructor
      · rintro ⟨j', h', -, he⟩
        cases he
      · intro ht
        exact absurd ⟨_, _, rfl⟩ ht
  · -- values
    intro x hx
    obtain ⟨j, h, hj, rfl⟩ := mem_ordAfter.mp hx
    show (imgA j).val = _
    rw [hcov.val j hj]
    exact (phys_inl D hH ⟨j, h⟩).symm
  · -- supports
    intro x hx
    obtain ⟨j, h, hj, rfl⟩ := mem_ordAfter.mp hx
    exact (hcov.supp j hj).trans (Z.st.part.phys_subset_rebook _ _)
  · -- equal images, equal bookings
    intro x hx x' hx' he
    obtain ⟨j, h, hj, rfl⟩ := mem_ordAfter.mp hx
    obtain ⟨j', h', hj', rfl⟩ := mem_ordAfter.mp hx'
    have hb := hcov.inj j hj j' hj' he
    show Z.st.part.rebook _ (Z.st.atom j).book = Z.st.part.rebook _ (Z.st.atom j').book
    rw [hb]
  · -- cores
    rw [hcores]
    exact cores_after D hcov hH hpl
  · -- ordinary records
    intro x hx
    rw [hrecs]
    rcases x with i | q
    · have hi : i ∈ I0 := Finset.mem_biUnion.mpr ⟨Sum.inl i, hx, Finset.mem_singleton_self i⟩
      have h1 : I1OpPhys.phys (gS W D c Z F bs).out.st
          ((gS W D c Z F bs).out.st.ord.entry (Sum.inl i)).op =
          I1OpPhys.phys Z.st (Z.st.ord.entry i).op :=
        I1VCompose.phys_out_conj W.P D Z (cc (commitBs c F bs)) bs hH.FA hH.loc hH.coarsen
          (Z.st.ord.entry i).op
      rw [h1]
      exact hcov.recO i hi
    · have hq : q.1 ∈ Q0 := Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨Sum.inr q, hx, Finset.mem_singleton_self _⟩))
      have h1 : I1OpPhys.phys (gS W D c Z F bs).out.st
          ((gS W D c Z F bs).out.st.ord.entry (Sum.inr q)).op =
          I1OpPhys.phys Z.st (Z.st.pend.entry q.1).op :=
        I1VCompose.phys_out_conj W.P D Z (cc (commitBs c F bs)) bs hH.FA hH.loc hH.coarsen
          (Z.st.pend.entry q.1).op
      rw [h1]
      exact hcov.recP q.1 hq
  · -- pending records
    intro q hq
    rw [hrecs]
    have hq0 : q.1 ∈ Q0 := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hq))
    have h1 : I1OpPhys.phys (gS W D c Z F bs).out.st ((gS W D c Z F bs).out.st.pend.entry q).op =
        I1OpPhys.phys Z.st (Z.st.pend.entry q.1).op :=
      I1VCompose.phys_out_conj W.P D Z (cc (commitBs c F bs)) bs hH.FA hH.loc hH.coarsen
        (Z.st.pend.entry q.1).op
    rw [h1]
    exact hcov.recP q.1 hq0
  · -- U
    rw [hU, hcov.U]
    rfl


/-- **(X2) for `𝔚` through the step** (register clauses only). -/
theorem tabCoh_opStep (hT : TabCoh Z.st F) (hR : ClockH F bs) :
    TabCoh (opStep W.P D c Z F bs).1.st (opStep W.P D c Z F bs).2 := by
  show TabCoh (gS W D c Z F bs).out.st (cc (commitBs c F bs))
  have hcores := commitBs_cores c bs F (bs_notSub hR)
  -- a table of a register core whose guard meets a committed `B` is assigned
  have hasg : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
      (gS W D c Z F bs).asgA j = none → ∀ q ∈ bs, ¬ Pc.iv.Sub q.2.1 := by
    intro j K ρ hK Pc _ hcl h q hq hsub
    obtain ⟨hne, -⟩ := hT.reg j K ρ hK
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    have hne' : (clip L (bs.get i).2.1).Nonempty :=
      Finset.Nonempty.mono (clip_mono hsub) (hcl ▸ hne)
    have hsub' : Pc.iv.Sub (tB (⟨i, hne'⟩ : TIx L bs)) := hsub
    apply (asgA_none_iff D j).mp h ⟨i, hne'⟩
    rw [asgAtom_table hK, ← hcl, Finset.inter_eq_left.mpr (clip_mono hsub')]
    exact hcl ▸ hne
  refine ⟨?_, ?_, ?_⟩
  · intro x K ρ hx
    rcases x with ⟨j, h⟩ | τ
    · have hK : (Z.st.atom j).kind = .table K ρ := hx
      obtain ⟨hne, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      refine ⟨hne, Pc, ?_, hcl⟩
      show Pc ∈ (commitBs c F bs).cores
      rw [hcores]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨hPc, ?_⟩)
      rw [List.all_eq_true]
      intro q hq
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hasg j K ρ hK Pc hPc hcl h q hq
    · have hK : AtomKind.table (clip L (tB τ)) ((gS W D c Z F bs).rho τ) = AtomKind.table K ρ := hx
      obtain ⟨e1, -⟩ := AtomKind.table.inj hK
      subst e1
      refine ⟨τ.2, newCore c (bs.get τ.1), ?_, rfl⟩
      show newCore c (bs.get τ.1) ∈ (commitBs c F bs).cores
      rw [hcores]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _))
  · intro Pc hPc hne
    have hPc' : Pc ∈ (commitBs c F bs).cores := hPc
    rw [hcores] at hPc'
    rcases List.mem_append.mp hPc' with h1 | h1
    · obtain ⟨hPcF, hsurv⟩ := List.mem_filter.mp h1
      obtain ⟨j, hj⟩ := hT.ex Pc hPcF hne
      have hun : (gS W D c Z F bs).asgA j = none := by
        rw [asgA_none_iff]
        intro τ ha
        obtain ⟨ρ, hρ⟩ := hj
        rw [asgAtom_table hρ] at ha
        have hm : Pc.iv.Meets (tB τ) := I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.mpr ha)
        have hsub : Pc.iv.Sub (tB τ) := hR.absorb _ (List.get_mem _ _) Pc hPcF
          (PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hR.K3 Pc hPcF)))
        have := (List.all_eq_true.mp hsurv) _ (List.get_mem bs τ.1)
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this hsub
      exact ⟨Sum.inl ⟨j, hun⟩, hj⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      exact ⟨Sum.inr ⟨i, hne⟩, ⟨_, rfl⟩⟩
  · intro x x' K hx hx'
    rcases x with ⟨j, h⟩ | τ
    · rcases x' with ⟨j', h'⟩ | τ'
      · have e : j = j' := hT.uniq j j' K hx hx'
        subst e
        rfl
      · exact (tab_new D hR τ' (Sum.inl ⟨j, h⟩)
          ((isTabOf_K hx' ⟨_, rfl⟩ : K = clip L (tB τ')) ▸ hx)).trans
          (tab_new D hR τ' (Sum.inr τ') ⟨_, rfl⟩).symm
    · have e : K = clip L (tB τ) := isTabOf_K hx ⟨_, rfl⟩
      subst e
      rw [tab_new D hR τ x' hx']

end Main

end I1TStep

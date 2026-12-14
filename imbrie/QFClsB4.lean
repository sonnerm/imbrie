import imbrie.QFClsPin
import imbrie.QRM7

/-! # QFClsB4 · conjugation frames are block-diagonal off the births (cls, round 3, probe `cls-r3-b4`)

New file; nothing existing edited. Log: `QF_CLS_cls-r3-b4.md`.

**Question (B4 of `QR_M7_W9G_log.md` section 2.4).** A conjugation frame `.un (.conj T) ...` on the path from the
root of a surviving term to a tagged node comes from `CExP.step` (`QPBXTermsCRun.lean:334-344`), with `T = g.Tall`,
`g = safeDataZ ...` the step datum of the run. Is `BlkD K T` (the condition of `QFClsTrS.UkOK`, hence of
`FrameBD` and `FrameKill`) true on a site set `K` unless a birth of the step has a site in `K`?

**What is proved here (pure run algebra, no hypothesis on the disorder):**
* `blkD_join`, `blkD_controlled`: a controlled unitary `BHFibers.controlled Q U` is block-diagonal on every `K`
  disjoint from its flip set `Q`;
* `blkD_gates`: a product of block-diagonal components;
* `blkD_Tall_ruleStrongG`, `blkD_Tall_safeDataZ`: `Tall` of the run's step datum (rule step: product of the
  `rotG` of the births, each controlled on `clip B`; fallback: `1`) is `BlkD K` whenever `K` is disjoint from
  `clip B` of every birth `τ` of the step (`TIdxG`);
* `mem_runHist_of_tidx`: such a birth is a record of clock `n` of `runHist (n+1)`, hence of `runHist j` for `n < j`;
* **`blkD_tall_of_no_birth`**: if no record of clock `>= c` of the history of the first `j` steps has a core
  site in `K`, then the `Tall` of every step `n` with `c <= n < j` is `BlkD K`;
* **`blkD_tall_of_not_prebProj`**: the same from the negation of the projected prebirth (`QRM7.PrebProjN`),
  given three explicit run facts: records have `B ⊆ S` (`hBS`), `K ⊆ Q` the key box (`hKQ`), and every site of `K`
  projects into the closed projected hull of the footprint (`hhull`);
* **`blkD_tall_of_not_psProj`**: the same at the run `F.runAt`, with `psProj F γ` itself (`histF` = `Hist.restrict`
  of the run history to the key box, by `rfl`).

**Not proved here** (marked in the log): that `hKQ` and `hhull` hold for the sites `K` that the transport layer
needs (root label sites projecting strictly inside the tail interval, active sites, `K_p`), that `hBS` holds for
the records of the actual run, and that the frames of the path above a node of clock `c` are exactly the
conjugations `Tall_n`, `c <= n < j`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.RS PX.RP PX.PW QPBXW QPBXT QPBXTC QFClsPin

namespace QFClsB4

variable {L : ℕ}

/-! ## 1. Controlled unitaries are block-diagonal off their flip sites -/

theorem blkD_join (K Q : Finset (Fin L)) (hKQ : Disjoint K Q) (A : BHFibers.Outside Q → BHFibers.Block Q) :
    BlkD K (BHFibers.join Q A) := by
  rw [blkD_iff_entries]
  intro u v huv
  rw [BHFibers.entry]
  refine ite_eq_right_iff.2 fun h => ?_
  exfalso
  apply huv
  intro x hx
  have hxQ : x ∉ Q := Finset.disjoint_left.1 hKQ hx
  have := congrFun h ⟨x, hxQ⟩
  simpa [BHFibers.labels, Equiv.piEquivPiSubtypeProd] using this

theorem blkD_controlled (K Q : Finset (Fin L)) (hKQ : Disjoint K Q)
    (U : BHFibers.Outside Q → Matrix.unitaryGroup (BHFibers.Inside Q) ℂ) :
    BlkD K ((BHFibers.controlled Q U : Matrix.unitaryGroup (Config L) ℂ) : Op L) :=
  blkD_join K Q hKQ _

/-! ## 2. Products of components -/

theorem blkD_list_prod (K : Finset (Fin L)) :
    ∀ l : List (Matrix.unitaryGroup (Config L) ℂ), (∀ g ∈ l, BlkD K (g : Op L)) →
      BlkD K ((l.prod : Matrix.unitaryGroup (Config L) ℂ) : Op L)
  | [], _ => by
      simpa using blkD_one K
  | g :: l, h => by
      rw [List.prod_cons]
      have h1 : BlkD K (g : Op L) := h g (List.mem_cons_self ..)
      have h2 := blkD_list_prod K l fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
      simpa using blkD_mul h1 h2

theorem blkD_gates (K : Finset (Fin L)) (xs : List (BHComponents.Component L))
    (h : ∀ x ∈ xs, BlkD K (x.2 : Op L)) :
    BlkD K ((BHComponents.gates xs : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  unfold BHComponents.gates
  refine blkD_list_prod K _ fun g hg => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h x hx

theorem blkD_Tall {I : Inter L} (s : StrongData I) (K : Finset (Fin L))
    (h : ∀ c : Fin s.part.n, BlkD K ((s.T c : Matrix.unitaryGroup (Config L) ℂ) : Op L)) :
    BlkD K ((s.Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  refine blkD_gates K _ fun x hx => ?_
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  exact h c

/-! ## 3. The step datum of the run -/

section Step
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (pass : Pass L) (Y : GState L)
  (R : PP.Reg)

theorem ruleStrongG_T (c : Fin (partG P par gate pass Y R).n) :
    (ruleStrongG P par D gate pass Y R).T c =
      if h : ∃ τ : TIdxG P par gate pass Y R, tCellG P par gate pass Y R τ = c then
        rotG P D pass Y (bCG (Classical.choose h)) (bBG (Classical.choose h)) else 1 := by
  dsimp only [ruleStrongG]

/-- **`Tall` of the rule's strong step is block-diagonal off the cores of its births.** -/
theorem blkD_Tall_ruleStrongG (K : Finset (Fin L))
    (hK : ∀ τ : TIdxG P par gate pass Y R, Disjoint K (clip L (bBG τ))) :
    BlkD K (((ruleStrongG P par D gate pass Y R).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  apply blkD_Tall (ruleStrongG P par D gate pass Y R) K
  intro c
  rw [show (ruleStrongG P par D gate pass Y R).T c = _ from ruleStrongG_T P par D gate pass Y R c]
  split_ifs with h
  · exact blkD_controlled K _ (hK _) _
  · simpa using blkD_one K

/-- **`Tall` of the run's step datum `safeDataZ`** (rule step if gated, else the fallback `T = 1`). -/
theorem blkD_Tall_safeDataZ (K : Finset (Fin L))
    (hK : ∀ τ : TIdxG P par gate (gpassZ P) Y R, Disjoint K (clip L (bBG τ))) :
    BlkD K (((safeDataZ P par D gate Y R).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  unfold safeDataZ
  split_ifs with h
  · exact blkD_Tall_ruleStrongG P par D gate (gpassZ P) Y R K hK
  · have : ((fallback P (gpassZ P Y)).Tall : Matrix.unitaryGroup (Config L) ℂ) = 1 := PX.gates_one _
    rw [this]
    simpa using blkD_one K

end Step

/-! ## 4. The births of the step are records of the history -/

section Hist
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg)

/-- The history of the run (as `FC.rHY` reads it): `I1OpRun.runHist` of the run `runStW`. -/
abbrev Hrun (j : ℕ) : PX.FH.Hist :=
  I1OpRun.runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) j

theorem hrun_mono {n m : ℕ} (h : n ≤ m) {b : PX.FH.BirthRec} (hb : b ∈ Hrun P par D gate Y0 R0 n) :
    b ∈ Hrun P par D gate Y0 R0 m := by
  induction m, h using Nat.le_induction with
  | base => exact hb
  | succ m _ ih =>
    show b ∈ Hrun P par D gate Y0 R0 m ++ _
    exact List.mem_append_left _ ih

/-- **Every birth `τ` of step `n` (with a nonempty core in `Λ`) is a record of clock `n` of the history of the first
`n + 1` steps, with the same core.** -/
theorem mem_hrun_of_tidx (n : ℕ)
    (τ : TIdxG P par gate (gpassZ P) (runStW P par D gate Y0 R0 n).1 (runStW P par D gate Y0 R0 n).2) :
    ∃ b ∈ Hrun P par D gate Y0 R0 (n + 1), b.k = n ∧ b.B = bBG τ := by
  refine ⟨⟨n, ((bsG P par gate (gpassZ P) (runStW P par D gate Y0 R0 n).1
      (runStW P par D gate Y0 R0 n).2).get τ.1).1, ((bsG P par gate (gpassZ P) (runStW P par D gate Y0 R0 n).1
      (runStW P par D gate Y0 R0 n).2).get τ.1).2.1, ((bsG P par gate (gpassZ P)
      (runStW P par D gate Y0 R0 n).1 (runStW P par D gate Y0 R0 n).2).get τ.1).2.2⟩, ?_, rfl, rfl⟩
  show _ ∈ Hrun P par D gate Y0 R0 n ++ I1OpRun.recsAt n _
  refine List.mem_append_right _ ?_
  unfold I1OpRun.recsAt
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

end Hist

/-! ## 5. The conjugation `Tall_n` is block-diagonal off the births of clock `>= n` -/

section Main
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg)

/-- **B4 (i), proved.** If no record of clock `>= c` of the history of the first `j` steps has a core site in `K`,
then for every step `n` with `c <= n < j` the conjugating unitary `Tall_n` of the run is block-diagonal on `K`. -/
theorem blkD_tall_of_no_birth (K : Finset (Fin L)) (c j : ℕ)
    (hno : ∀ b ∈ Hrun P par D gate Y0 R0 j, c ≤ b.k → ∀ y ∈ K, ¬ QPBXTCCls.InIv b.B ((y : ℕ) : ℤ)) :
    ∀ n, c ≤ n → n < j →
      BlkD K (((safeDataZ P par D gate (runStW P par D gate Y0 R0 n).1
        (runStW P par D gate Y0 R0 n).2).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  intro n hcn hnj
  refine blkD_Tall_safeDataZ P par D gate _ _ K fun τ => ?_
  obtain ⟨b, hb, hk, hB⟩ := mem_hrun_of_tidx P par D gate Y0 R0 n τ
  rw [Finset.disjoint_left]
  intro y hyK hyc
  rw [mem_clip] at hyc
  refine hno b (hrun_mono P par D gate Y0 R0 (by omega) hb) (by omega) y hyK ?_
  rw [hB]
  exact hyc

end Main

/-! ## 6. From the projected prebirth oracle -/

section Prebirth
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg)

/-- **B4 (i)+(ii), conditional on three run facts.** With `H = Hist.restrict Q (history of the first j steps)` (the
local history `locHist`), if the node `σ` is not projected-prebirth then `Tall_n` is block-diagonal on `K`, for
every `n` with `σ.clock <= n < j`, provided
* `hBS`: records of the history have `B ⊆ S`;
* `hKQ`: every site of `K` lies in the key box `Q` (so a birth with a core site in `K` has a guard meeting `Q`);
* `hhull`: every site of `K` projects into the closed projected hull of the footprint (with the slack `Hc`). -/
theorem blkD_tall_of_not_prebProj (K : Finset (Fin L)) (σ : SInfo L) (j : ℕ) (ρ : ℕ → ℕ) (O : Finset ℕ) (Hc : ℕ)
    (Q : PP.Iv)
    (hBS : ∀ b ∈ Hrun P par D gate Y0 R0 j, b.B.Sub b.S)
    (hKQ : ∀ y ∈ K, QPBXTCCls.InIv Q ((y : ℕ) : ℤ))
    (hhull : ∀ y ∈ K, ∃ x₁ x₂ : ℤ, QPBXTCCls.FootN σ x₁ ∧ QPBXTCCls.FootN σ x₂ ∧
      QRM7.piS ρ O x₁ ≤ QRM7.piS ρ O ((y : ℕ) : ℤ) + Hc ∧ QRM7.piS ρ O ((y : ℕ) : ℤ) ≤ QRM7.piS ρ O x₂ + Hc)
    (hnp : ¬ QRM7.PrebProjN ρ O Hc (PX.FH.Hist.restrict Q (Hrun P par D gate Y0 R0 j)) σ) :
    ∀ n, σ.clock ≤ n → n < j →
      BlkD K (((safeDataZ P par D gate (runStW P par D gate Y0 R0 n).1
        (runStW P par D gate Y0 R0 n).2).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  refine blkD_tall_of_no_birth P par D gate Y0 R0 K σ.clock j ?_
  intro b hb hk y hyK hyB
  apply hnp
  have hyS : QPBXTCCls.InIv b.S ((y : ℕ) : ℤ) :=
    ⟨le_trans (hBS b hb).1 hyB.1, le_trans hyB.2 (hBS b hb).2⟩
  have hyQ := hKQ y hyK
  have hmeet : b.S.Meets Q := ⟨le_trans hyS.1 hyQ.2, le_trans hyQ.1 hyS.2⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, h1, h2⟩ := hhull y hyK
  refine ⟨b, ?_, hk, x₁, x₂, ((y : ℕ) : ℤ), hx₁, hx₂, Or.inr hyB, h1, h2⟩
  unfold PX.FH.Hist.restrict
  exact List.mem_filter.2 ⟨hb, decide_eq_true hmeet⟩

end Prebirth

/-! ## 7. At the family `F`, with `psProj` itself -/

section Family
open QPRun QPT2Cover QPT2Code QRM7

variable (F : RuleFam) (γ : ℝ)

/-- The local history `histF` of the run is `Hist.restrict (QIv key)` of the history `Hrun` of the run (`rfl`). -/
theorem histF_eq (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    QPBXTCCls.histF F γ L ω j i = PX.FH.Hist.restrict (QIv (key F γ ω L j i))
      (Hrun (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
        (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
        (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j) := rfl

/-- **B4 at the family, with `psProj`.** If the node `σ` is not projected-prebirth (`psProj`), then for every step
`n` with `σ.clock <= n < j` the conjugating unitary of the run's step `n` (the `T` of the frame
`.un (.conj T)` of `QPBXTermsCRun.cexStepOrd`) is block-diagonal on every `K` satisfying `hKQ`, `hhull`, given `hBS`. -/
theorem blkD_tall_of_not_psProj (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) (σ : SInfo L) (K : Finset (Fin L))
    (hBS : ∀ b ∈ Hrun (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
        (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
        (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j, b.B.Sub b.S)
    (hKQ : ∀ y ∈ K, QPBXTCCls.InIv (QIv (key F γ ω L j i)) ((y : ℕ) : ℤ))
    (hhull : ∀ y ∈ K, ∃ x₁ x₂ : ℤ, QPBXTCCls.FootN σ x₁ ∧ QPBXTCCls.FootN σ x₂ ∧
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x₁ ≤
        piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) + (F.P γ).s ∧
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) ≤
        piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x₂ + (F.P γ).s)
    (hnp : ¬ psProj F γ L ω j i t τ σ) :
    ∀ n, σ.clock ≤ n → n < j →
      BlkD K (((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L n).1
        (F.runAt γ ω L n).2).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) :=
  blkD_tall_of_not_prebProj (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) K σ j (QUY1Tree.rootCell (St F γ ω L j))
    (repF F γ L ω j i) (F.P γ).s (QIv (key F γ ω L j i)) hBS hKQ hhull hnp

/-- **B4 at the family, with `hBS` discharged** (the actual history is admissible, `QPBX.adm_rHY`, on the unit box,
under the run hypothesis `LegalRunHyp`): the remaining hypotheses are the two geometric facts `hKQ`, `hhull` about
the site set `K`. -/
theorem blkD_tall_of_not_psProj' {C θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (L : ℕ) (ω : Disorder) (hω : AJGood.UnitBox ω)
    (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) (σ : SInfo L) (K : Finset (Fin L))
    (hKQ : ∀ y ∈ K, QPBXTCCls.InIv (QIv (key F γ ω L j i)) ((y : ℕ) : ℤ))
    (hhull : ∀ y ∈ K, ∃ x₁ x₂ : ℤ, QPBXTCCls.FootN σ x₁ ∧ QPBXTCCls.FootN σ x₂ ∧
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x₁ ≤
        piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) + (F.P γ).s ∧
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) ≤
        piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x₂ + (F.P γ).s)
    (hnp : ¬ psProj F γ L ω j i t τ σ) :
    ∀ n, σ.clock ≤ n → n < j →
      BlkD K (((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L n).1
        (F.runAt γ ω L n).2).Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hω L j
  exact blkD_tall_of_not_psProj F γ L ω j i t τ σ K (fun b hb => (hA.recs b hb).BS) hKQ hhull hnp

end Family

end QFClsB4

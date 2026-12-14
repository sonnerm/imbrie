import imbrie.QRCSDPar
import imbrie.QRCSParT

/-! # QRCSDParPf · parity lemmas for the run (partial; see `QR_CSDPAR_log.md`) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open MBL ImbrieModel PX PX.PW PX.RS I1WRun QRCSPar I1OpStep
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. Every core of the register lies in a stored cell (from `B ⊆ S`) -/

/-- Every core of the register has its interval inside a stored cell. -/
def CoreCell (R : PP.Reg) : Prop := ∀ P ∈ R.cores, ∃ d ∈ R.cells, P.iv.Sub d

theorem sub_trans {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K := by
  obtain ⟨a, b⟩ := h1; obtain ⟨c, d⟩ := h2; exact ⟨by omega, by omega⟩

theorem coreCell_commitOne {R : PP.Reg} (c : PP.StepCfg) (C B S : PP.Iv) (hBS : B.Sub S)
    (h : CoreCell R) : CoreCell (R.commitOne c C B S) := by
  intro P hP
  simp only [PP.Reg.commitOne, List.mem_append, List.mem_filter, List.mem_singleton] at hP
  rcases hP with ⟨hP, -⟩ | rfl
  · obtain ⟨d, hd, hsub⟩ := h P hP
    by_cases hdS : d.Sub S
    · exact ⟨S, by simp [PP.Reg.commitOne], sub_trans hsub hdS⟩
    · exact ⟨d, by simp [PP.Reg.commitOne, hd, hdS], hsub⟩
  · exact ⟨S, by simp [PP.Reg.commitOne], hBS⟩

theorem coreCell_commitBs (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hbs : ∀ b ∈ bs, b.2.1.Sub b.2.2) : ∀ F : PP.Reg, CoreCell F → CoreCell (commitBs c F bs) := by
  induction bs with
  | nil => intro F h; exact h
  | cons q bs ih =>
    intro F h
    exact ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) _
      (coreCell_commitOne c _ _ _ (hbs q List.mem_cons_self) h)

theorem coreCell_cc {R : PP.Reg} (h : CoreCell R) : CoreCell (cc R) := h

theorem coreCell_reg0 : CoreCell I1Geom.reg0 := by
  intro P hP
  simp [I1Geom.reg0] at hP

/-- **A free site lies in no core**, for a state whose flags are those of the register's stored cells. -/
theorem not_mem_core_of_free {X : State L} {R : PP.Reg} {x : Fin L}
    (hflag : ∀ c, X.isPart c = flagOf L R.cells X.part c) (hfree : X.isPart (X.part.cellOf x) = false)
    (hcc : CoreCell R) : ∀ P ∈ R.cores, x ∉ clip L P.iv := by
  intro P hP hx
  obtain ⟨d, hd, hsub⟩ := hcc P hP
  have hxd : x ∈ clip L d := clip_mono hsub hx
  have : X.isPart (X.part.cellOf x) = true := by
    rw [hflag]
    unfold flagOf
    simp only [decide_eq_true_eq]
    exact ⟨d, hd, x, Finset.mem_inter.2 ⟨X.part.mem_cellOf x, hxd⟩⟩
  rw [hfree] at this
  exact absurd this (by simp)


/-! ## 2. The register of the run -/

section RunReg
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
  (plus : Config L) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

theorem runC_F_succ (k : ℕ) : (RunC par W D n μ ω o plus H fl (k + 1)).F =
    cc (commitBs (cfg W.par (RunC par W D n μ ω o plus H fl k).Y.st.k) (RunC par W D n μ ω o plus H fl k).F
      (I1OpRun.birthsAt H k)) := by
  unfold RunC; rw [QPS6eIv.runF_succ]; rfl

theorem runC_F_zero : (RunC par W D n μ ω o plus H fl 0).F = cc I1Geom.reg0 := rfl

theorem runC_coreCell (hH : ∀ k', ∀ b ∈ I1OpRun.birthsAt H k', b.2.1.Sub b.2.2) (k : ℕ) :
    CoreCell (RunC par W D n μ ω o plus H fl k).F := by
  induction k with
  | zero => rw [runC_F_zero]; exact coreCell_cc coreCell_reg0
  | succ k ih => rw [runC_F_succ]; exact coreCell_cc (coreCell_commitBs _ _ (hH k) _ ih)

/-- The flags of the state at clock `k + 1` are those of the stored cells of its register. -/
theorem runC_flag_succ (k : ℕ) (c) :
    (RunC par W D n μ ω o plus H fl (k + 1)).Y.st.isPart c =
      flagOf L (RunC par W D n μ ω o plus H fl (k + 1)).F.cells
        (RunC par W D n μ ω o plus H fl (k + 1)).Y.st.part c := by
  unfold RunC
  exact rfl

/-- **The free site is in no core of the register** (`RunCoreCellStmt` is a theorem). -/
theorem runC_free_core (hH : ∀ k', ∀ b ∈ I1OpRun.birthsAt H k', b.2.1.Sub b.2.2) (k : ℕ) (x : Fin L)
    (hfree : FreeAt (RunC par W D n μ ω o plus H fl k).Y x) :
    ∀ P ∈ (RunC par W D n μ ω o plus H fl k).F.cores, x ∉ clip L P.iv := by
  cases k with
  | zero => intro P hP; rw [runC_F_zero] at hP; simp [cc, I1Geom.reg0] at hP
  | succ k =>
    exact not_mem_core_of_free (runC_flag_succ par W D n μ ω o plus H fl k) hfree
      (runC_coreCell par W D n μ ω o plus H fl hH (k + 1))

end RunReg

/-! ## 3. The pass -/

section Pass
open QRCSParT

/-- The hypotheses at a free site `x` of the pass input `X`. -/
structure PassHyp (x : Fin L) (par : I1FRun.Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (X : State L) : Prop where
  hS : ParAt x false (X.S : Op L)
  hcl : CoresKeep x (I1TCover.coreList X F gt)
  hrec : ∀ i, ∃ b, ParAt x b (X.ord.entry i).op
  hpend : ∀ q, ∃ b, ParAt x b (X.pend.entry q).op
  hatom : ∀ j, ParAt x false (X.atom j).op

variable {x : Fin L} {par : I1FRun.Params} {P : Params} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {X : State L}
  {lng : X.ord.idx → Prop}

theorem goffT_par (h : PassHyp x par F gt X) {b : Bool} (i : X.ord.idx) (hb : ParAt x b (X.ord.entry i).op) :
    ParAt x b (I1WPass.goff X (I1WTRun.compPrimT par P F gt X) i) := by
  unfold I1WPass.goff
  cases b
  · exact hb.sub (splitT_par_false par X F gt h.hS h.hcl _)
  · have : (I1WTRun.compPrimT par P F gt X).gd i = 0 :=
      splitT_eq_zero_of_par par X F gt h.hS (fun Q hQ => (h.hcl Q hQ).1) hb
    rw [this, sub_zero]; exact hb

theorem aghatT_par {b : Bool} (i : X.ord.idx) (hb : ParAt x b (X.ord.entry i).op) :
    ParAt x b (I1WPass.Aghat P X (I1WTRun.compPrimT par P F gt X) i) := by
  unfold I1WPass.Aghat
  refine ParAt.sum _ _ fun t _ => ?_
  unfold I1WPass.Ahat
  exact (compPrimT_A_par par P F gt X i t (PXPar.goff_par X i hb)).smul _

theorem RT_par (h : PassHyp x par F gt X) {b : Bool} (i : X.ord.idx) (hb : ParAt x b (X.ord.entry i).op) :
    ParAt x b (FC.R P X (I1WTRun.compPrimT par P F gt X) lng i) := by
  have hD : ParAt x false X.D := PXPar.D_par X h.hatom
  unfold FC.R
  split_ifs
  · exact hb
  · refine (goffT_par h i hb).add ?_
    have := (aghatT_par (par := par) (P := P) (F := F) (gt := gt) i hb).comm hD
    simpa using this

end Pass

section Pass2
open QRCSParT

variable {x : Fin L} {par : I1FRun.Params} {P : Params} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {X : State L}
  {lng : X.ord.idx → Prop}

theorem nestT_par (h : PassHyp x par F gt X) {m : ℕ} (F₀ : Op L) (w : Fin m → FC.AccIx P X
    (I1WTRun.compPrimT par P F gt X) lng) {b₀ : Bool} (h₀ : ParAt x b₀ F₀) :
    ∃ b, ParAt x b (FC.nest P X (I1WTRun.compPrimT par P F gt X) lng F₀ w) := by
  refine ⟨_, nest_par_gen P X _ lng F₀ w b₀ (fun i => Classical.choose (h.hrec (w i).1.1)) h₀ fun i => ?_⟩
  exact compPrimT_A_par par P F gt X _ _ (PXPar.goff_par X _ (Classical.choose_spec (h.hrec (w i).1.1)))

theorem sOpT_par (h : PassHyp x par F gt X) (s : FC.Seed P X (I1WTRun.compPrimT par P F gt X) lng) :
    ∃ b, ParAt x b (FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng s) := by
  obtain ⟨⟨i, k⟩, hv⟩ := s
  obtain ⟨b, hb⟩ := h.hrec i
  cases k
  · exact ⟨b, hb⟩
  · exact ⟨false, splitT_par_false par X F gt h.hS h.hcl _⟩
  · exact ⟨b, goffT_par h i hb⟩
  · exact ⟨b, RT_par h i hb⟩
  · exact ⟨b, hb⟩

theorem wOpT_par (h : PassHyp x par F gt X) (w : FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) :
    ∃ b, ParAt x b (FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) := by
  obtain ⟨b₀, h₀⟩ := sOpT_par h w.2.1.1
  obtain ⟨b, hb⟩ := nestT_par h _ w.2.1.2 h₀
  exact ⟨b, hb.smul _⟩

/-- **The pass keeps definite parities at a free site.** -/
theorem pass_parState (h : PassHyp x par F gt X) :
    ParState (FC.wstateZ P X (I1WTRun.compPrimT par P F gt X) lng) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rcases g with i | w
    · exact h.hrec i.1
    · exact wOpT_par h w.1
  · intro q
    rcases q with (q | i | w | w) | z
    · exact h.hpend q
    · obtain ⟨b, hb⟩ := h.hrec i.1
      exact ⟨b, RT_par h i.1 hb⟩
    · exact wOpT_par h w.1
    · obtain ⟨b₀, h₀⟩ := h.hpend w.2.1.1
      obtain ⟨b, hb⟩ := nestT_par h _ w.2.1.2 h₀
      exact ⟨b, hb.smul _⟩
    · obtain ⟨b₀, h₀⟩ := h.hrec z.2.1.1.1
      obtain ⟨b, hb⟩ := nestT_par h _ z.2.1.2 (RT_par h z.2.1.1.1 h₀)
      exact ⟨b, hb.smul _⟩
  · intro a
    rcases a with j | i
    · exact h.hatom j
    · exact splitT_par_false par X F gt h.hS h.hcl _

end Pass2

/-! ## 4. The step -/

section Step

variable {x : Fin L}

theorem parAt_tsum {ι : Type*} {b : Bool} (f : ι → Op L) (h : ∀ i, ParAt x b (f i)) :
    ParAt x b (∑' i, f i) := by
  by_cases hs : Summable f
  · intro u v huv
    have h1 : (∑' i, f i) u = ∑' i, f i u := Pi.tsum_apply hs
    have h2 : (∑' i, f i u) v = ∑' i, f i u v := Pi.tsum_apply (Pi.summable.1 hs u)
    have h3 : (∑' i, f i) u v = ∑' i, f i u v := by rw [h1]; exact h2
    rw [h3] at huv
    obtain ⟨i, hi⟩ : ∃ i, f i u v ≠ 0 := by
      by_contra hne
      apply huv
      have hne' : ∀ i, f i u v = 0 := fun i => by_contra fun hi => hne ⟨i, hi⟩
      simp [hne']
    exact h i u v hi
  · rw [tsum_eq_zero_of_not_summable hs]; exact ParAt.zero b

theorem controlled_par (Q : Finset (Fin L)) (V : BHFibers.Outside Q → Matrix.unitaryGroup (BHFibers.Inside Q) ℂ)
    (hx : x ∉ Q) : ParAt x false ((BHFibers.controlled Q V : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  intro u v h
  have h' : (BHFibers.labels Q u).2 = (BHFibers.labels Q v).2 := by
    by_contra hne
    apply h
    show BHFibers.join Q (fun e => (V e).val) u v = 0
    rw [BHFibers.entry]
    simp [hne]
  have := congrFun h' ⟨x, hx⟩
  have e : u x = v x := this
  simp [e]

variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

theorem stepT_par (hB : ∀ τ : TIx L bs, x ∉ clip L (tB τ)) (c' : Fin (sPart L R').n) :
    ParAt x false ((stepStrong P D Z R' bs).T c' : Op L) := by
  unfold stepStrong
  dsimp only
  split_ifs with h
  · exact controlled_par _ _ (hB _)
  · exact ParAt.one

theorem tallS_par (hB : ∀ τ : TIx L bs, x ∉ clip L (tB τ)) :
    ParAt x false ((stepStrong P D Z R' bs).Tall : Op L) := by
  unfold StrongData.Tall ImbrieModel.BHComponents.gates
  apply list_prod_par
  intro g hg
  obtain ⟨⟨S, g'⟩, hmem, rfl⟩ := List.mem_map.1 hg
  obtain ⟨c', hc'⟩ := List.mem_ofFn.1 hmem
  simp only [Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  exact stepT_par P D Z R' bs hB c'

end Step

section Step2

variable {x : Fin L} (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- An assigned pending record is `AsgPend` for its table's `C`. -/
theorem asgQ_spec {q : Z.st.pend.idx} {τ : TIx L bs} (h : (stepStrong P D Z R' bs).asgQ q = some τ) :
    AsgPend P Z (tC τ) q := by
  unfold stepStrong at h
  dsimp only at h
  split_ifs at h with hex
  · have := Classical.choose_spec hex
    rw [Option.some.injEq] at h
    rw [← h]; exact this

theorem oldGates_par (s : StrongData Z.inter) (hG : ∀ c, ParAt x false (Z.st.gate c : Op L)) (c' : Fin s.part.n) :
    ParAt x false (s.oldGates c' : Op L) := by
  unfold StrongData.oldGates
  apply list_prod_par
  intro g hg
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
  exact hG c

/-- **One step keeps definite parities (and the gates keep `x`)** at a site that lies in no `B` of the births, when
the assigned pending records keep `x`. -/
theorem step_par (hB : ∀ τ : TIx L bs, x ∉ clip L (tB τ)) (hZ : ParState Z.st x)
    (hG : ∀ c, ParAt x false (Z.st.gate c : Op L))
    (hAsg : ∀ (q : Z.st.pend.idx) (τ : TIx L bs), AsgPend P Z (tC τ) q → ParAt x false (Z.st.pend.entry q).op) :
    ParState (stepData P D Z R' bs).outSt x ∧ ∀ c, ParAt x false ((stepData P D Z R' bs).outSt.gate c : Op L) := by
  have hT : ParAt x false ((stepStrong P D Z R' bs).Tall : Op L) := tallS_par P D Z R' bs hB
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g
    rcases g with i | q
    · obtain ⟨b, hb⟩ := h1 i
      exact ⟨b, hT.conj hb⟩
    · obtain ⟨b, hb⟩ := h2 q.1
      exact ⟨b, hT.conj hb⟩
  · intro q
    obtain ⟨b, hb⟩ := h2 q.1
    exact ⟨b, hT.conj hb⟩
  · intro a
    rcases a with j | τ
    · exact h3 j.1
    · show ParAt x false ((stepStrong P D Z R' bs).Ftab τ)
      have hA : ParAt x false ((stepStrong P D Z R' bs).Atab τ) := by
        unfold StrongData.Atab
        refine ParAt.add (ParAt.sum _ _ fun j _ => h3 j) (parAt_tsum _ fun q => ?_)
        split_ifs with hq
        · exact hAsg q τ (asgQ_spec P D Z R' bs hq)
        · exact ParAt.zero false
      exact hT.conj hA
  · intro c'
    show ParAt x false ((stepStrong P D Z R' bs).T c' * (stepStrong P D Z R' bs).oldGates c' : Op L)
    exact (stepT_par P D Z R' bs hB c').mul (oldGates_par (x := x) Z _ hG c')

end Step2

/-! ## 5. The start, the gates, the filter, the births' cells -/

section Glue

theorem isDiag_par {x : Fin L} {A : Op L} (h : A.IsDiag) : ParAt x false A := by
  intro u v huv
  by_cases e : u = v
  · subst e; simp
  · exact absurd (h e) huv

theorem prodGate_par {x : Fin L} (X : State L) (hG : ∀ c, ParAt x false (X.gate c : Op L)) :
    ParAt x false (X.S : Op L) := by
  unfold PX.State.S ImbrieModel.BHComponents.gates
  apply list_prod_par
  intro g hg
  obtain ⟨⟨S, g'⟩, hmem, rfl⟩ := List.mem_map.1 hg
  unfold PX.Partition.parts at hmem
  obtain ⟨c', hc'⟩ := List.mem_ofFn.1 hmem
  simp only [Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  exact hG c'

/-- **The start.** -/
theorem start_par (W : WPar) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) (x : Fin L) :
    ParState (FC.startStYm W.P n μ ω o L plus) x ∧
      ∀ c, ParAt x false ((FC.startStYm W.P n μ ω o L plus).gate c : Op L) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun c => ?_⟩
  · intro g; exact ⟨_, term_par (x := x) (FC.ordTermYm W.P n μ ω o L g.1)⟩
  · intro q; exact ⟨_, term_par (x := x) (FC.pendTermYm W.P n μ ω o L q.1)⟩
  · intro a
    rcases a with b | i
    · cases b with
      | inl i => exact ParAt.diagonal _
      | inr k => exact ParAt.diagonal _
    · refine isDiag_par ?_
      exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)).1
  · show ParAt x false (1 : Op L)
    exact ParAt.one

/-- The filter keeps the parity state and the gates. -/
theorem filter_par {fl : ℕ → GState L → GState L} (hfl : PendZR fl) (j : ℕ) (Z : GState L) {x : Fin L}
    (hZ : ParState Z.st x) : ParState (fl j Z).st x := by
  obtain ⟨c, hc⟩ := hfl j Z
  rw [hc]
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨h1, fun q => ?_, h3⟩
  obtain ⟨b, hb⟩ := h2 q
  exact ⟨b, hb.smul _⟩

theorem filter_gate {fl : ℕ → GState L → GState L} (hfl : PendZR fl) (j : ℕ) (Z : GState L) {x : Fin L}
    (hG : ∀ c, ParAt x false (Z.st.gate c : Op L)) : ∀ c, ParAt x false ((fl j Z).st.gate c : Op L) := by
  obtain ⟨c, hc⟩ := hfl j Z
  have key : ∀ Z' : GState L, Z' = QPFRowRing.setPend Z (fun q => c q • (Z.st.pend.entry q).op) →
      ∀ c' : Fin Z'.st.part.n, ParAt x false (Z'.st.gate c' : Op L) := by
    rintro _ rfl c'
    exact hG c'
  exact key _ hc

/-! ### cells of the births -/

theorem cov_commitOne {R : PP.Reg} (c : PP.StepCfg) (C B S : PP.Iv) {I : PP.Iv}
    (h : ∃ d ∈ R.cells, I.Sub d) : ∃ d ∈ (R.commitOne c C B S).cells, I.Sub d := by
  obtain ⟨d, hd, hsub⟩ := h
  by_cases hdS : d.Sub S
  · exact ⟨S, by simp [PP.Reg.commitOne], sub_trans hsub hdS⟩
  · exact ⟨d, by simp [PP.Reg.commitOne, hd, hdS], hsub⟩

theorem cov_commitBs (c : PP.StepCfg) {I : PP.Iv} (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ R : PP.Reg, (∃ d ∈ R.cells, I.Sub d) → ∃ d ∈ (commitBs c R bs).cells, I.Sub d := by
  induction bs with
  | nil => intro R h; exact h
  | cons q bs ih => intro R h; exact ih _ (cov_commitOne c _ _ _ h)

theorem births_cov (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hbs : ∀ b ∈ bs, b.2.1.Sub b.2.2) :
    ∀ (R : PP.Reg), ∀ b ∈ bs, ∃ d ∈ (commitBs c R bs).cells, b.2.1.Sub d := by
  induction bs with
  | nil => intro R b hb; simp at hb
  | cons q bs ih =>
    intro R b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact cov_commitBs c bs _ ⟨b.2.2, by simp [PP.Reg.commitOne], hbs b List.mem_cons_self⟩
    · exact ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) _ b hb

end Glue

section Main
open QRCSParT

theorem passHyp_of {x : Fin L} (par : I1FRun.Params) (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hZ : ParState X x) (hG : ∀ c, ParAt x false (X.gate c : Op L))
    (hcore : ∀ P ∈ F.cores, x ∉ clip L P.iv) : PassHyp x par F gt X := by
  have hS := prodGate_par (x := x) X hG
  refine ⟨hS, ?_, hZ.1, hZ.2.1, hZ.2.2⟩
  intro Q hQ
  unfold I1TCover.coreList at hQ
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hQ
  have hPc' := (I1TCover.mem_regIn.1 hPc).1
  refine ⟨hcore Pc hPc', ?_⟩
  show ParAt x false (I1TCover.tabSum X (clip L Pc.iv))
  unfold I1TCover.tabSum
  exact ParAt.sum _ _ fun j _ => phys_par X hS (hZ.2.2 j)

end Main

end QRCSD

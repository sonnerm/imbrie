import imbrie.QRCSPar
import imbrie.FCRun
import imbrie.I1FInst

/-! # QRCSParT · the flip-parity lemma for the run's pass `compPrimT` (transfer of `QRCSPar`)

Log: `QR_CSPART_log.md`. `QRCSPar` is stated for `Weak.*` (`gd = pinch`, `A = Weak.A`). The run uses
`FC.cpassC` with the primitives `compPrimT par P F gt X` (`gd = splitT`, `A = shellS`). Transfer lemmas:

* (T2) `TmapL_par_false`, `TmapL_eq_zero_of_par`: `TmapL` keeps `x` (is diagonal at `x`) when `x` is in
  no core, and kills every operator of odd parity at `x` (the pinching on the free sites);
* (T3) `shellS_par`: `shellS` is a weighted sum of `Weak.A` of the states `{X with plus := y}`, and keeps
  the parity of `Weak.goff X`;
* (T4) `splitT_par_false`, `splitT_eq_zero_of_par`;
* (T5) `wOp_par_T`: parity of `FC.wOp` for `compPrimT`.
Headlines: `pinch_wOp_eq_zero_T`, `splitT_wOp_eq_zero`, `gd_carried_word_eq_zero_T`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QRCSParT

open MBL PX QRCSPar

variable {L : ℕ}

/-! ### Polynomials, `adFun`, `tau`, `pinch` -/

theorem ParAt.pow {x : Fin L} {K : Op L} (hK : ParAt x false K) (n : ℕ) : ParAt x false (K ^ n) := by
  induction n with
  | zero => simpa using ParAt.one (x := x) (L := L)
  | succ n ih => rw [pow_succ]; simpa using ih.mul hK

theorem aeval_par {x : Fin L} {K : Op L} (hK : ParAt x false K) (p : Polynomial ℂ) :
    ParAt x false (Polynomial.aeval K p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (ParAt.one (x := x)).smul a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    simpa using ih.mul hK

/-- `φ(ad K)` keeps the flip parity at `x` when `K` keeps `x` (the spectral projectors of `K` are
Lagrange polynomials in `K`). -/
theorem adFun_par {x : Fin L} {b : Bool} {K W : Op L} (φ : ℝ → ℂ) (hK : ParAt x false K)
    (hW : ParAt x b W) : ParAt x b (I1FCalc.adFun K φ W) := by
  unfold I1FCalc.adFun
  split_ifs with hH
  swap
  · exact ParAt.zero b
  set V : Finset ℝ := Finset.univ.image hH.eigenvalues with hVdef
  have hV : ∀ i, hH.eigenvalues i ∈ V := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [I1FCalc.calcR_eq_sproj hH.eigenvalues φ W hV]
  refine ParAt.sum _ _ fun μ hμ => ParAt.sum _ _ fun ν hν => ParAt.smul _ ?_
  have hsp : ∀ μ ∈ V, ParAt x false (I1FCalc.sproj (I1FCalc.canQ hH) hH.eigenvalues μ) := by
    intro μ hμ
    rw [(I1FCalc.canQ_isRes hH).sproj_eq_aeval hH.eigenvalues hV hμ, I1FCalc.resOp_canQ]
    exact aeval_par hK _
  simpa using ((hsp μ hμ).mul hW).mul (hsp ν hν)

theorem adFun_zero (K : Op L) (φ : ℝ → ℂ) : I1FCalc.adFun K φ 0 = 0 := by
  unfold I1FCalc.adFun
  split_ifs
  · simp [I1FCalc.calcR]
  · rfl

theorem tau_par {x : Fin L} {b : Bool} {B : Finset (Fin L)} (hx : x ∉ B) {A : Op L}
    (hA : ParAt x b A) : ParAt x b (I1FTens.tau B A) := by
  intro u v h
  unfold I1FTens.tau MBL.localize at h
  rw [Matrix.of_apply] at h
  split_ifs at h with hc
  · obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    have := hA _ _ hw
    have hxs : x ∈ Bᶜ := Finset.mem_compl.2 hx
    simpa [MBL.splice, hxs] using this
  · exact absurd rfl h

theorem tau_zero (B : Finset (Fin L)) : I1FTens.tau B (0 : Op L) = 0 := by
  have := I1FTens.tau_smul B 0 (0 : Op L)
  simpa using this

/-- Pinching a set containing `x` leaves only entries that keep `x`. -/
theorem pinch_par_false {x : Fin L} {F : Finset (Fin L)} (hx : x ∈ F) (A : Op L) :
    ParAt x false (I1FTens.pinch F A) := by
  intro u v h
  rw [I1FTens.pinch_apply] at h
  split_ifs at h with hc
  · simp [hc x hx]
  · exact absurd rfl h

theorem pinch_eq_zero_of_par {x : Fin L} {F : Finset (Fin L)} (hx : x ∈ F) {A : Op L}
    (hA : ParAt x true A) : I1FTens.pinch F A = 0 := by
  have h1 := pinch_par_false hx A
  have h2 : ParAt x true (I1FTens.pinch F A) :=
    fun u v h => by
      rw [I1FTens.pinch_apply] at h
      split_ifs at h
      · exact hA u v h
      · exact absurd rfl h
  exact ParAt.eq_zero h2 h1

/-! ### (T2) `TmapL` -/

theorem Tcore_par {x : Fin L} {b : Bool} (par : I1FRun.Params) (P : I1FRun.Core L) (hxB : x ∉ P.B)
    (hK : ParAt x false P.K) {W : Op L} (hW : ParAt x b W) : ParAt x b (I1FRun.Tcore par P W) := by
  unfold I1FRun.Tcore
  exact (adFun_par _ hK hW |>.smul _).add ((tau_par hxB hW).smul _)

theorem Tcore_zero (par : I1FRun.Params) (P : I1FRun.Core L) : I1FRun.Tcore par P 0 = 0 := by
  unfold I1FRun.Tcore
  rw [adFun_zero, tau_zero]; simp

theorem Tlist_zero (par : I1FRun.Params) (cl : List (I1FRun.Core L)) : I1FRun.Tlist par cl 0 = 0 := by
  induction cl with
  | nil => rfl
  | cons P Ps ih => simp only [I1FRun.Tlist, Tcore_zero, ih]

theorem Tlist_par {x : Fin L} {b : Bool} (par : I1FRun.Params) (cl : List (I1FRun.Core L))
    (hcl : ∀ P ∈ cl, x ∉ P.B ∧ ParAt x false P.K) {W : Op L} (hW : ParAt x b W) :
    ParAt x b (I1FRun.Tlist par cl W) := by
  induction cl generalizing W with
  | nil => exact hW
  | cons P Ps ih =>
    simp only [I1FRun.Tlist]
    exact ih (fun Q hQ => hcl Q (List.mem_cons_of_mem _ hQ))
      (Tcore_par par P (hcl P (List.mem_cons_self ..)).1 (hcl P (List.mem_cons_self ..)).2 hW)

theorem mem_freeL {x : Fin L} {cl : List (I1FRun.Core L)} (hx : ∀ P ∈ cl, x ∉ P.B) :
    x ∈ I1TCover.freeL cl := by
  simp only [I1TCover.freeL, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx

/-- **(T2a)** `TmapL` is diagonal at a site in no core, for every operator. -/
theorem TmapL_par_false {x : Fin L} (par : I1FRun.Params) (cl : List (I1FRun.Core L))
    (hcl : ∀ P ∈ cl, x ∉ P.B ∧ ParAt x false P.K) (W : Op L) :
    ParAt x false (I1TCover.TmapL par cl W) :=
  Tlist_par par cl hcl (pinch_par_false (mem_freeL fun P hP => (hcl P hP).1) W)

/-- **(T2b)** `TmapL` kills every operator of odd parity at a site in no core. -/
theorem TmapL_eq_zero_of_par {x : Fin L} (par : I1FRun.Params) (cl : List (I1FRun.Core L))
    (hx : ∀ P ∈ cl, x ∉ P.B) {W : Op L} (hW : ParAt x true W) : I1TCover.TmapL par cl W = 0 := by
  unfold I1TCover.TmapL
  rw [pinch_eq_zero_of_par (mem_freeL hx) hW, Tlist_zero]


/-! ### (T4) `splitT` -/

/-- The core hypothesis: `x` lies in no core of `coreList`, and each table keeps `x`. -/
def CoresKeep (x : Fin L) (cl : List (I1FRun.Core L)) : Prop :=
  ∀ P ∈ cl, x ∉ P.B ∧ ParAt x false P.K

theorem phys_par {x : Fin L} {b : Bool} (Y : State L) (hS : ParAt x false (Y.S : Op L)) {W : Op L}
    (hW : ParAt x b W) : ParAt x b (I1OpPhys.phys Y W) := by
  unfold I1OpPhys.phys
  simpa using (hS.star.mul hW).mul hS

/-- **(T4a)** `splitT` is diagonal at `x`: for every operator, when `S` and the cores keep `x`. -/
theorem splitT_par_false {x : Fin L} (par : I1FRun.Params) (Y : State L) (F : PP.Reg)
    (gt : PP.Iv → ℝ × ℝ) (hS : ParAt x false (Y.S : Op L))
    (hcl : CoresKeep x (I1TCover.coreList Y F gt)) (W : Op L) :
    ParAt x false (I1WTRun.splitT par Y F gt W) := by
  unfold I1WTRun.splitT
  exact ParAt.conj hS (TmapL_par_false par _ hcl _)

/-- **(T4b)** `splitT` kills every operator of odd parity at `x`. -/
theorem splitT_eq_zero_of_par {x : Fin L} (par : I1FRun.Params) (Y : State L) (F : PP.Reg)
    (gt : PP.Iv → ℝ × ℝ) (hS : ParAt x false (Y.S : Op L))
    (hx : ∀ P ∈ I1TCover.coreList Y F gt, x ∉ P.B) {W : Op L} (hW : ParAt x true W) :
    I1WTRun.splitT par Y F gt W = 0 := by
  unfold I1WTRun.splitT
  rw [TmapL_eq_zero_of_par par _ hx (phys_par Y hS hW)]
  simp

/-! ### (T3) `shellS` -/

section Shell
variable {x : Fin L}

/-- `Weak.A` has the flip parity of `g^off`. -/
theorem A_par {b : Bool} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (h : ParAt x b (Weak.goff X i)) : ParAt x b (Weak.A P X i t) := by
  unfold Weak.A antisym
  refine ParAt.smul _ (ParAt.sub ?_ (ParAt.conjTranspose ?_)) <;>
  · obtain ⟨k, hk⟩ := PXPar.pv_eq_ofScalar (Weak.frame X i) (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i)) t
    rw [hk]
    refine h.of_entry fun u v huv => ?_
    rw [PXPar.pull_ofScalar_lift] at huv
    exact right_ne_zero_of_mul huv

/-- **(T3)** `shellS` is a weighted sum of `Weak.A` of the states `{X with plus := y}`, hence has
the parity of `Weak.goff X i` (which does not read `plus`). -/
theorem shellS_par {b : Bool} (P : Params) (cs : I1WPrim.Units L) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) (h : ParAt x b (Weak.goff X i)) : ParAt x b (I1WPrim.shellS P cs X i t) :=
  ParAt.sum _ _ fun y _ => (A_par P { X with plus := y } i t h).smul _

end Shell

/-! ### (T5) words of the run's pass -/

section Words
variable {x : Fin L} (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

theorem nest_eq_foldl {m : ℕ} (F₀ : Op L) (w : Fin m → PX.FC.AccIx P X π lng) :
    PX.FC.nest P X π lng F₀ w = (List.finRange m).foldl
      (fun Y i => PX.comm (I1WPass.Ahat P X π (w i).1.1 (w i).1.2) Y) F₀ := by
  unfold PX.FC.nest
  rw [List.ofFn_eq_map, List.foldl_map]

/-- Parity of a nest, for any primitives `π` whose shells have definite parities. -/
theorem nest_par_gen {m : ℕ} (F₀ : Op L) (w : Fin m → PX.FC.AccIx P X π lng) (b₀ : Bool)
    (pw : Fin m → Bool) (h₀ : ParAt x b₀ F₀)
    (hw : ∀ i, ParAt x (pw i) (π.A (w i).1.1 (w i).1.2)) :
    ParAt x ((List.finRange m).foldl (fun c i => xor (pw i) c) b₀) (PX.FC.nest P X π lng F₀ w) := by
  rw [nest_eq_foldl]
  exact foldl_comm_par (fun i => I1WPass.Ahat P X π (w i).1.1 (w i).1.2) pw _
    (fun i _ => (hw i).smul _) F₀ b₀ h₀

theorem wOp_par_gen (w : PX.FC.Word P X π lng) (b₀ : Bool) (pw : Fin w.1 → Bool)
    (h₀ : ParAt x b₀ (PX.FC.sOp P X π lng w.2.1.1))
    (hw : ∀ i, ParAt x (pw i) (π.A (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)) :
    ParAt x ((List.finRange w.1).foldl (fun c i => xor (pw i) c) b₀) (PX.FC.wOp P X π lng w) :=
  (nest_par_gen P X π lng _ _ b₀ pw h₀ hw).smul _

end Words

section Run
variable {x : Fin L} (par : I1FRun.Params) (P : Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
  (X : State L) (lng : X.ord.idx → Prop)

/-- `compPrimT`'s shells have the parity of the rule's `g^off`. -/
theorem compPrimT_A_par {b : Bool} (i : X.ord.idx) (t : ShellIx X.aIdx)
    (h : ParAt x b (Weak.goff X i)) : ParAt x b ((I1WTRun.compPrimT par P F gt X).A i t) :=
  shellS_par P _ X i t h

/-- **(T5)** Parity form for the run's word. -/
theorem wOp_par_T (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (b₀ : Bool)
    (pw : Fin w.1 → Bool)
    (h₀ : ParAt x b₀ (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1))
    (hw : ∀ i, ParAt x (pw i) (Weak.goff X (w.2.1.2 i).1.1)) :
    ParAt x ((List.finRange w.1).foldl (fun c i => xor (pw i) c) b₀)
      (PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) :=
  wOp_par_gen P X _ lng w b₀ pw h₀ fun i => compPrimT_A_par par P F gt X _ _ (hw i)

/-- One flipping shell `i₀`, everything else keeping `x`: the run's word has parity `true`. -/
theorem wOp_par_single_T (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (i₀ : Fin w.1)
    (hseed : ParAt x false (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) :
    ParAt x true (PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) := by
  have h := wOp_par_T par P F gt X lng w false (fun i => decide (i = i₀)) hseed (fun i => by
    by_cases hi : i = i₀
    · subst hi; simpa using hflip
    · simpa [hi] using hkeep i hi)
  rwa [foldl_xor_single i₀ _ (List.nodup_finRange _) (List.mem_finRange _)] at h

/-- **Headline 1 (analogue of `pinch_wOp_eq_zero`).** -/
theorem pinch_wOp_eq_zero_T (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (i₀ : Fin w.1)
    (hseed : ParAt x false (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) :
    PX.pinch (PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) = 0 :=
  ParAt.pinch_eq_zero (wOp_par_single_T par P F gt X lng w i₀ hseed hflip hkeep)

/-- **Headline 2 (the run's `gd` of the word).** In any state `Y` whose cell factor and cores keep `x`,
`splitT` of the word is `0` (`gd = splitT`, not `pinch`). -/
theorem splitT_wOp_eq_zero (Y : State L) (hS : ParAt x false (Y.S : Op L))
    (hx : ∀ Q ∈ I1TCover.coreList Y F gt, x ∉ Q.B)
    (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (i₀ : Fin w.1)
    (hseed : ParAt x false (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) :
    I1WTRun.splitT par Y F gt (PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) = 0 :=
  splitT_eq_zero_of_par par Y F gt hS hx (wOp_par_single_T par P F gt X lng w i₀ hseed hflip hkeep)

/-- **Headline 3 (analogue of `gd_carried_word_eq_zero`).** A record of the intermediate state `I`
of parity `true` at `x` (e.g. the word of the frozen statement) is carried through a strong step
birthless at `x`, and promoted at the next pass of the run (`compPrimT` on `s.out`) to the zero atom. -/
theorem gd_carried_eq_zero_T {I : Inter L} (s : StrongData I) (hs : IsStrong s) (i : I.st.ord.idx)
    (hpar : ParAt x true (I.st.ord.entry i).op)
    (hx : ∀ c', x ∈ s.part.cell c' →
      (∃ c, I.st.part.cell c = s.part.cell c') ∧ ∀ τ, s.tCell τ ≠ c')
    (hS : ParAt x false (s.out.S : Op L))
    (hcore : ∀ Q ∈ I1TCover.coreList s.out F gt, x ∉ Q.B) :
    (I1WPass.promote s.out (I1WTRun.compPrimT par P F gt s.out) i).op = 0 :=
  splitT_eq_zero_of_par par s.out F gt hS hcore
    (carry_par (Q := s.part) _ (tall_par_of_strong s hs hx) hpar)

/-- **Headline 3, word form**: the word of the run's pass, as the record `i` of `I`. -/
theorem gd_carried_word_eq_zero_T {I : Inter L} (s : StrongData I) (hs : IsStrong s)
    (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (i₀ : Fin w.1)
    (i : I.st.ord.idx) (hi : (I.st.ord.entry i).op = PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w)
    (hseed : ParAt x false (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1))
    (hflip : ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1))
    (hkeep : ∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1))
    (hx : ∀ c', x ∈ s.part.cell c' →
      (∃ c, I.st.part.cell c = s.part.cell c') ∧ ∀ τ, s.tCell τ ≠ c')
    (hS : ParAt x false (s.out.S : Op L))
    (hcore : ∀ Q ∈ I1TCover.coreList s.out F gt, x ∉ Q.B) :
    (I1WPass.promote s.out (I1WTRun.compPrimT par P F gt s.out) i).op = 0 :=
  gd_carried_eq_zero_T par P F gt s hs i
    (hi ▸ wOp_par_single_T par P F gt X lng w i₀ hseed hflip hkeep) hx hS hcore

end Run


/-! ### Satisfiability witness (no cores, the `QRCSPar.Wit` word)

`F = reg0` (no core), so `coreUnits = []`, `AllOne` holds, `shellS = Weak.A` (`shellS_allOne`), and the
run's word `[Â_base(σˣ), Z]` of `FC.Word` (with `lng = False`) has the operator of `QRCSPar.Wit.w`. -/

namespace WitT

open QRCSPar.Wit

def gt0 : PP.Iv → ℝ × ℝ := fun _ => (1, 1)
def lng0 : Xw.ord.idx → Prop := fun _ => False
abbrev πw : I1WPass.Prim Xw := I1WTRun.compPrimT I1FInst.par0 Pw I1Geom.reg0 gt0 Xw

theorem allOne : I1WPrim.AllOne (I1WPrim.coreUnits (L := 1) I1Geom.reg0 gt0) := by
  intro c hc
  simp [I1WPrim.coreUnits, I1Geom.reg0] at hc

theorem A_eq (i : Xw.ord.idx) (t : ShellIx Xw.aIdx) : πw.A i t = Weak.A Pw Xw i t :=
  I1WPrim.shellS_allOne Pw allOne Xw i t

theorem Ahat_eq (i : Xw.ord.idx) (t : ShellIx Xw.aIdx) :
    I1WPass.Ahat Pw Xw πw i t = Weak.Ahat Pw Xw i t := by
  simp only [I1WPass.Ahat, I1WPass.cap, Weak.Ahat, Weak.cap, A_eq]

theorem tI_short : tI ∈ PX.FC.short Pw Xw πw lng0 := by
  unfold PX.FC.short
  exact Finset.mem_filter.2 ⟨true_sel, fun h => h⟩

def seed' : PX.FC.Seed Pw Xw πw lng0 := ⟨(fI, .unsel), false_not_sel⟩

def sh' : PX.FC.AccIx Pw Xw πw lng0 :=
  ⟨(tI, ShellIx.base), by
    unfold PX.FC.accSet
    exact Finset.mem_biUnion.2 ⟨tI, tI_short, Finset.mem_image.2 ⟨_, base_acc, rfl⟩⟩⟩

theorem retained' : PX.FC.Retained Pw Xw πw lng0 seed' (fun _ : Fin 1 => sh') := by
  intro i
  refine ⟨⟨0, by show 0 < 1; omega⟩, ?_⟩
  exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_univ _),
    Finset.mem_union_left _ (Finset.mem_univ _)⟩

/-- The run's word `[Â_base(σˣ), Z]`. -/
def w' : PX.FC.Word Pw Xw πw lng0 := ⟨1, ⟨(seed', fun _ => sh'), le_rfl, retained'⟩⟩

theorem wOp_eq : PX.FC.wOp Pw Xw πw lng0 w' = Weak.wOp Pw Xw w := by
  unfold PX.FC.wOp Weak.wOp PX.FC.nest Weak.nest
  simp only [Ahat_eq]
  rfl

/-- **Satisfiability witness for the run's pass**: all hypotheses of `pinch_wOp_eq_zero_T` hold, the
word operator is nonzero, and its pinch is `0`. -/
theorem witness_T : ∃ (par : I1FRun.Params) (P : Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : State 1) (lng : X.ord.idx → Prop)
    (w : PX.FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) (i₀ : Fin w.1) (x : Fin 1),
    ParAt x false (PX.FC.sOp P X (I1WTRun.compPrimT par P F gt X) lng w.2.1.1) ∧
    ParAt x true (Weak.goff X (w.2.1.2 i₀).1.1) ∧
    (∀ i, i ≠ i₀ → ParAt x false (Weak.goff X (w.2.1.2 i).1.1)) ∧
    PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w ≠ 0 ∧
    PX.pinch (PX.FC.wOp P X (I1WTRun.compPrimT par P F gt X) lng w) = 0 := by
  have hs : ParAt x0 false (PX.FC.sOp Pw Xw πw lng0 w'.2.1.1) := Wit.hseed
  have hf : ParAt x0 true (Weak.goff Xw (w'.2.1.2 i0).1.1) := Wit.hflip
  have hk : ∀ i, i ≠ i0 → ParAt x0 false (Weak.goff Xw (w'.2.1.2 i).1.1) := Wit.hkeep
  refine ⟨I1FInst.par0, Pw, I1Geom.reg0, gt0, Xw, lng0, w', i0, x0, hs, hf, hk, ?_, ?_⟩
  · rw [wOp_eq]; exact Wit.wOp_ne_zero
  · exact pinch_wOp_eq_zero_T I1FInst.par0 Pw I1Geom.reg0 gt0 Xw lng0 w' i0 hs hf hk

end WitT

end QRCSParT

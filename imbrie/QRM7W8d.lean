import imbrie.QPBXMEx
import imbrie.QPBXEncFNest
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPBXWO
import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QRM7W8b
import imbrie.QRM7W8c

/-! # QRM7W8d · M7 W8: the labeled J2 along the run (`LJ2RunStmt`), hence `ActWinR`

Round of 2026-12-09 (night+). Log: `QR_M7_W8_log.md`. New file.

* §1 Support algebra (`MFI.SupportedOn`, via the entry form `CrowdedRun.Entries`): blocks on sites inside the
  support, entrywise products with kernels that read only the support, `antisym`, nested commutators, sums.
* §2 `SuppL` through every node of `CEx` (`SuppL.leaf/res/note/pinch/conj/word/shell`).
* §3 `LJ2` at the start, through the pass (`lj2_pass`) and through a step (`lj2_step`), with the kernel locality
  `W8KerLoc` and the support of the residual as inputs.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPBXM QPBXW QPBXT QPBXTC QPBXTCStop

namespace QRM7

open CLEx CEx QPClsWin

variable {L : ℕ}

/-! ## 1. Support algebra -/

section Alg

theorem w8d_supp_zero (W : Finset (Fin L)) : MFI.SupportedOn W (0 : Op L) :=
  fun _ _ _ => Commute.zero_right _

theorem w8d_supp_add {W : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn W A)
    (hB : MFI.SupportedOn W B) : MFI.SupportedOn W (A + B) :=
  fun j hj P => (hA j hj P).add_right (hB j hj P)

theorem w8d_supp_mul {W : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn W A)
    (hB : MFI.SupportedOn W B) : MFI.SupportedOn W (A * B) :=
  fun j hj P => (hA j hj P).mul_right (hB j hj P)

theorem w8d_supp_smul {W : Finset (Fin L)} {A : Op L} (c : ℂ) (hA : MFI.SupportedOn W A) :
    MFI.SupportedOn W (c • A) :=
  fun j hj P => (hA j hj P).smul_right c

theorem w8d_supp_comm {W : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn W A)
    (hB : MFI.SupportedOn W B) : MFI.SupportedOn W (PX.comm A B) :=
  (w8d_supp_mul hA hB).sub (w8d_supp_mul hB hA)

theorem w8d_supp_listSum {W : Finset (Fin L)} :
    ∀ l : List (Op L), (∀ x ∈ l, MFI.SupportedOn W x) → MFI.SupportedOn W l.sum
  | [], _ => by simpa using w8d_supp_zero W
  | x :: l, h => by
      rw [List.sum_cons]
      exact w8d_supp_add (h x List.mem_cons_self)
        (w8d_supp_listSum l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem w8d_supp_foldl {W : Finset (Fin L)} :
    ∀ (l : List (Op L)) (x : Op L), MFI.SupportedOn W x → (∀ A ∈ l, MFI.SupportedOn W A) →
      MFI.SupportedOn W (l.foldl (fun Y A => PX.comm A Y) x)
  | [], x, hx, _ => hx
  | A :: l, x, hx, h => by
      simp only [List.foldl_cons]
      exact w8d_supp_foldl l _ (w8d_supp_comm (h A List.mem_cons_self) hx)
        fun B hB => h B (List.mem_cons_of_mem _ hB)

theorem w8d_supp_G {W : Finset (Fin L)} {m : ℕ} {x : Op L} {φ : Fin m → Op L}
    (hx : MFI.SupportedOn W x) (hφ : ∀ k, MFI.SupportedOn W (φ k)) :
    MFI.SupportedOn W (QPBXMono.G x φ) :=
  w8d_supp_foldl _ _ hx fun A hA => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
    exact hφ k

theorem w8d_splice_in {W : Finset (Fin L)} (u w : Config L) {s : Fin L} (hs : s ∈ W) :
    MBL.splice W u w s = u s := by
  simp [MBL.splice, hs]

/-- **An entrywise product with a kernel that reads only `W` keeps the support `W`.** -/
theorem w8d_supp_schur {W : Finset (Fin L)} {X : Op L} (hX : MFI.SupportedOn W X)
    {κ : Config L → Config L → ℝ}
    (hκ : ∀ u u' v v' : Config L, (∀ s ∈ W, u s = u' s) → (∀ s ∈ W, v s = v' s) → κ u v = κ u' v') :
    MFI.SupportedOn W (Matrix.of fun u v => (κ u v : ℂ) * X u v) := by
  have hE := ImbrieModel.CrowdedRun.entries_of_support hX
  refine ImbrieModel.CrowdedRun.Entries.support ⟨fun s t hst => ?_, fun s t hst w => ?_⟩
  · simp [hE.zero s t hst]
  · simp only [Matrix.of_apply]
    rw [hE.splice s t hst w, hκ _ s _ t (fun x hx => w8d_splice_in s w hx)
      (fun x hx => w8d_splice_in t w hx)]

/-- **A block on sites inside `W` keeps the support `W`.** -/
theorem w8d_supp_cmp {W S : Finset (Fin L)} (hS : S ⊆ W) (z z' : Config L) {X : Op L}
    (hX : MFI.SupportedOn W X) : MFI.SupportedOn W (QPBXW.cmp S z z' X) := by
  have hE := ImbrieModel.CrowdedRun.entries_of_support hX
  have hent : ∀ u v, QPBXW.cmp S z z' X u v =
      (if Agree S z u then 1 else 0) * X u v * (if Agree S z' v then 1 else 0) := by
    intro u v
    simp [QPBXW.cmp, proj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hAg : ∀ (y u w : Config L), Agree S y (MBL.splice W u w) ↔ Agree S y u := by
    intro y u w
    constructor <;> intro h x hx
    · rw [← w8d_splice_in u w (hS hx)]; exact h x hx
    · rw [w8d_splice_in u w (hS hx)]; exact h x hx
  refine ImbrieModel.CrowdedRun.Entries.support ⟨fun s t hst => ?_, fun s t hst w => ?_⟩
  · rw [hent, hE.zero s t hst]; simp
  · rw [hent, hent, hE.splice s t hst w, hAg, hAg]

/-- **The shell operation keeps the support** if its kernel reads only `W`. -/
theorem w8d_supp_shellHom {W : Finset (Fin L)} {X : Op L} (hX : MFI.SupportedOn W X) (c : ℝ)
    {κ : Config L → Config L → ℝ}
    (hκ : ∀ u u' v v' : Config L, (∀ s ∈ W, u s = u' s) → (∀ s ∈ W, v s = v' s) → κ u v = κ u' v') :
    MFI.SupportedOn W (QPBXMono.shellHom c κ X) := by
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  exact w8d_supp_smul _ (PX.antisym_supp (w8d_supp_schur hX hκ))

end Alg

/-! ## 2. `SuppL` through the nodes -/

section Nodes
variable {W : Finset (Fin L)}

theorem SuppL.leaf {k : LeafKind} {X : Op L} (h : MFI.SupportedOn W X) : SuppL W (.leaf k X) := by
  intro cut a ha
  simp only [labelingsC, List.mem_singleton] at ha
  subst ha
  exact h

theorem SuppL.res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L}
    (h : MFI.SupportedOn W (ceval (.res lg e n sh D))) : SuppL W (.res lg e n sh D) := by
  intro cut a ha
  simp only [labelingsC, List.mem_singleton] at ha
  subst ha
  exact h

/-- The value of an expression is the sum of its labelings, so `SuppL` gives the support of the value. -/
theorem SuppL.ceval {e : CEx L} (h : SuppL W e) : MFI.SupportedOn W (ceval e) := by
  rw [ceval_eq_sum_labelingsC (stdPlanC fun _ => false) e]
  refine w8d_supp_listSum _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact h _ a ha

theorem SuppL.note {m : Note L} {e : CEx L} (h : SuppL W e) : SuppL W (.note m e) := by
  intro cut a ha
  by_cases hc : (stdPlanC cut).cut m = true
  · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at ha
    subst ha
    exact h.ceval
  · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨w, -, b, hb, rfl⟩ := ha
    have hk : (stdPlanC cut).kidSites (.note m e) 0 = ∅ := rfl
    simp only [lEvalC, UKind.op, hk, w8_cmp_empty]
    exact h cut b hb

theorem SuppL.pinch {e : CEx L} (h : SuppL W e) : SuppL W (.pinch e) := by
  intro cut a ha
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w, -, b, hb, rfl⟩ := ha
  have hk : (stdPlanC cut).kidSites (.pinch e) 0 = ∅ := rfl
  simp only [lEvalC, UKind.op, hk, w8_cmp_empty]
  exact w8_supp_pinch (h cut b hb)

theorem SuppL.conj {T : Op L} {e : CEx L}
    (hT : ∀ A : Op L, MFI.SupportedOn W A → MFI.SupportedOn W (T * A * star T)) (h : SuppL W e) :
    SuppL W (.conj T e) := by
  intro cut a ha
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w, -, b, hb, rfl⟩ := ha
  have hk : (stdPlanC cut).kidSites (.conj T e) 0 = ∅ := rfl
  simp only [lEvalC, UKind.op, hk, w8_cmp_empty]
  exact hT _ (h cut b hb)

/-- A word whose seed is not a reference leaf has no labeled slot. -/
theorem w8d_kid_word (cut : Note L → Bool) (c : ℝ) (s : CEx L) (m : ℕ) (sh : Fin m → CEx L) (n : ℕ)
    (hs : ∀ X, s ≠ .leaf .ref X) : (stdPlanC cut).kidSites (.word c s m sh) n = ∅ := by
  unfold stdPlanC
  simp only
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq; exact absurd rfl (hs _)
  · rfl

theorem SuppL.word {c : ℝ} {s : CEx L} {m : ℕ} {sh : Fin m → CEx L} (hs : ∀ X, s ≠ .leaf .ref X)
    (h0 : SuppL W s) (hk : ∀ k, SuppL W (sh k)) : SuppL W (.word c s m sh) := by
  intro cut a ha
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
  have hfk := mem_choices_iff hf
  have hval : ∀ k, (f k).1.1 = ∅ ∧ (f k).2 ∈ labelingsC (stdPlanC cut) (sh k) := by
    intro k
    obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 (hfk k)
    obtain ⟨b, hb, he'⟩ := List.mem_map.1 hw
    rw [← he']
    exact ⟨w8d_kid_word cut c s m sh _ hs, hb⟩
  simp only [lEvalC, w8d_kid_word cut c s m sh 0 hs, w8_cmp_empty]
  refine w8d_supp_smul _ (w8d_supp_G (h0 cut a0 ha0) fun k => ?_)
  rw [(hval k).1, w8_cmp_empty]
  exact hk k cut _ (hval k).2

/-- **A shell node keeps the support** if its label sites lie in `W`, its principal is `SuppL W`, and its
kernel reads only `W` for every choice of connector blocks. -/
theorem SuppL.shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {p : CEx L} {n : ℕ}
    {nums : Fin n → NumD L} {cs : Fin n → CEx L} (hS : σ.S ⊆ W) (hp : SuppL W p)
    (hκ : ∀ (Xs : Fin n → Op L) (u u' v v' : Config L), (∀ s ∈ W, u s = u' s) → (∀ s ∈ W, v s = v' s) →
      (κ0 * ∏ k, numF (nums k) (Xs k)) u v = (κ0 * ∏ k, numF (nums k) (Xs k)) u' v') :
    SuppL W (.shell σ c κ0 p n nums cs) := by
  intro cut a ha
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w0, -, a0, ha0, f, -, rfl⟩ := ha
  have hS0 : (stdPlanC cut).kidSites (.shell σ c κ0 p n nums cs) 0 = σ.S := rfl
  simp only [lEvalC]
  rw [hS0]
  exact w8d_supp_shellHom (w8d_supp_cmp hS _ _ (hp cut a0 ha0)) c (hκ _)

end Nodes

/-! ## 3. The labeled J2 along the run -/

/-- No record expression of a ledger is a reference leaf (they are all `note`-headed in the run). -/
structure NoRef {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i X, e.ord i ≠ .leaf .ref X
  pend : ∀ q X, e.pend q ≠ .leaf .ref X

theorem lj2_start (Y : GState L) (hJ : PX.J2 Y.st) : LJ2 (CExP.start Y) where
  ord i := SuppL.note (SuppL.leaf (hJ.ord i).1)
  pend q := SuppL.note (SuppL.leaf (hJ.pend q).1)

theorem noRef_start (Y : GState L) : NoRef (CExP.start Y) :=
  { ord := fun _ _ h => (by cases h), pend := fun _ _ h => (by cases h) }

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

/-- **A shell formed at the pass is supported on the sites of `Σ_t`.** -/
theorem suppL_cshExC (hb : I1RPShell.Book Y) (hL : LJ2 e) (c : ℝ) (x : Weak.AccIx P Y.st) :
    SuppL (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)) (cshExC P j e c x.1.1 x.1.2) := by
  have hS := QPBXEncFNest.sinfo_S_sub_tBook P j hb x
  refine SuppL.shell hS ((hL.ord x.1.1).offd.mono
    (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook _ _ _))) ?_
  intro Xs u u' v v' hu hv
  have hu' : ∀ s ∈ QLWin.winS Y.st.part (Y.st.ord.entry x.1.1).book (QLWin.dl x.1.2) (QLWin.dr x.1.2),
      u s = u' s := fun s hs => hu s (hS hs)
  have hv' : ∀ s ∈ QLWin.winS Y.st.part (Y.st.ord.entry x.1.1).book (QLWin.dl x.1.2) (QLWin.dr x.1.2),
      v s = v' s := fun s hs => hv s (hS hs)
  simp only [Pi.mul_apply, Finset.prod_apply]
  rw [w8c_kz_loc P Y.st x.1.1 x.1.2 u u' v v' hu' hv']
  congr 1
  exact Finset.prod_congr rfl fun k _ => w8c_numF_loc Y.st x.1.1 x.1.2 k _ u u' v v' hu' hv'

theorem suppL_cshellEx (hb : I1RPShell.Book Y) (hL : LJ2 e) (x : Weak.AccIx P Y.st) :
    SuppL (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)) (cshellEx P j e x) :=
  suppL_cshExC P j hb hL _ x

theorem suppL_cresEx (hR : ∀ i ∈ Weak.sel P Y.st,
      MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (ceval (cresEx P j e i)))
    {i : Y.st.ord.idx} (hi : i ∈ Weak.sel P Y.st) :
    SuppL (Y.st.part.phys (Weak.base Y.st i)) (cresEx P j e i) :=
  SuppL.res (hR i hi)

theorem suppL_cseedEx (hR : ∀ i ∈ Weak.sel P Y.st,
      MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (ceval (cresEx P j e i)))
    (hL : LJ2 e) (s : Weak.Seed P Y.st) :
    SuppL (Y.st.part.phys (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hL.ord i
  · exact (hL.ord i).pinch
  · exact (hL.ord i).offd
  · exact suppL_cresEx P j hR (Finset.mem_filter.1 hv.1).1
  · exact (hL.ord i).mono (Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _))

theorem cseedEx_noRef (hN : NoRef e) (s : Weak.Seed P Y.st) (X : Op L) : cseedEx P j e s ≠ .leaf .ref X := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hN.ord i X
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · exact hN.ord i X

theorem suppL_cwordEx (hb : I1RPShell.Book Y) (hN : NoRef e) (hR : ∀ i ∈ Weak.sel P Y.st,
      MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (ceval (cresEx P j e i)))
    (hL : LJ2 e) (w : Weak.Word P Y.st) :
    SuppL (Y.st.part.phys (Weak.wBook P Y.st w)) (cwordEx P j e w) :=
  SuppL.word (cseedEx_noRef P j hN _)
    ((suppL_cseedEx P j hR hL _).mono (Y.st.part.phys_mono Finset.subset_union_left))
    fun k => (suppL_cshellEx P j hb hL _).mono (QPBXEncFNest.phys_tBook_sub_wBook P w k)

/-- **The labeled J2 through the weak pass.** -/
theorem lj2_pass (hb : I1RPShell.Book Y) (hN : NoRef e) (hR : ∀ i ∈ Weak.sel P Y.st,
      MFI.SupportedOn (Y.st.part.phys (Weak.base Y.st i)) (ceval (cresEx P j e i)))
    (hL : LJ2 e) : LJ2 (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact (hL.ord i.1).note
    · exact (suppL_cwordEx P j hb hN hR hL w.1).note
  pend := by
    rintro ((q | i | w | w) | z)
    · exact (hL.pend q).note
    · exact (suppL_cresEx P j hR i.2).note
    · exact (suppL_cwordEx P j hb hN hR hL w.1).note
    · refine (SuppL.word (hN.pend _) ?_ fun k => ?_).note
      · exact (hL.pend _).mono (Y.st.part.phys_mono Finset.subset_union_left)
      · exact (suppL_cshellEx P j hb hL _).mono (QPBXEncFNest.phys_shell_sub_ext P w.shells _ k)
    · refine (SuppL.word (fun X h => by cases h) ?_ fun k => ?_).note
      · exact (suppL_cresEx P j hR z.seed_sel).mono (Y.st.part.phys_mono Finset.subset_union_left)
      · exact (suppL_cshellEx P j hb hL _).mono (QPBXEncFNest.phys_shell_sub_ext P z.shells _ k)

theorem noRef_pass : NoRef (e.pass P j) := { ord := fun _ _ h => (by cases h), pend := fun _ _ h => (by cases h) }

end Pass

/-- **The labeled J2 through a gated step** whose unitary keeps the support on unions of new cells. -/
theorem lj2_step {Z : GState L} (g : GData Z) {e : CExP Z}
    (hT : ∀ (K : Finset (Fin g.part.n)) (A : Op L), MFI.SupportedOn (g.part.phys K) A →
      MFI.SupportedOn (g.part.phys K) ((g.Tall : Op L) * A * star (g.Tall : Op L)))
    (hL : LJ2 e) : LJ2 (e.step g) where
  ord := by
    rintro (i | q)
    · exact (SuppL.conj (hT _) ((hL.ord i).mono (Partition.phys_subset_rebook Z.st.part g.part _))).note
    · exact (SuppL.conj (hT _) ((hL.pend q.1).mono (Partition.phys_subset_rebook Z.st.part g.part _))).note
  pend q := (SuppL.conj (hT _) ((hL.pend q.1).mono (Partition.phys_subset_rebook Z.st.part g.part _))).note

theorem noRef_step {Z : GState L} (g : GData Z) {e : CExP Z} : NoRef (e.step g) :=
  { ord := fun _ _ h => (by cases h), pend := fun _ _ h => (by cases h) }

/-! ## 4. The run -/

section Run
variable {F : RuleFam} {γ : ℝ}

/-- The residual of the run evaluates to `Weak.R`. -/
theorem w8d_ceval_cresEx (ω : Disorder) (L j : ℕ) (i : (F.runAt γ ω L j).1.st.ord.idx) :
    ceval (cresEx (F.Pr γ ω) j (texCAt F γ ω L j) i) = Weak.R (F.Pr γ ω) (F.runAt γ ω L j).1.st i := by
  rw [ceval_eq_teval, toT_cresEx (e := texCAt F γ ω L j) (atomSound_texCW _ _ _ _ _ _ j), toT_texCAt]
  show QPBXM.Ex.eval (TEx.forget (tresEx (F.Pr γ ω) j (texAt F γ ω L j) i)) = _
  have h : TEx.forget (tresEx (F.Pr γ ω) j (texAt F γ ω L j) i) =
      QPBXM.resEx (F.Pr γ ω) (texAt F γ ω L j).forget i := rfl
  rw [h, forget_texAt]
  exact QPBXM.eval_resEx (sound_exAt F γ ω L j) i

/-- **The labeled J2 at every clock of a legal run** (on the unit box). -/
theorem lj2_texCAt {C θ0 β' : ℝ} {K : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (hω : AJGood.UnitBox ω) (L : ℕ) :
    ∀ j, LJ2 (texCAt F γ ω L j) ∧ NoRef (texCAt F γ ω L j)
  | 0 => ⟨lj2_start _ (QPFacts.run_inv h hω L 0).1.wf.j2, noRef_start _⟩
  | j + 1 => by
      have ih := lj2_texCAt h hω L j
      have hX := (QPFacts.run_inv h hω L j).1.wf
      have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
      have hb : I1RPShell.Book (F.runAt γ ω L j).1 := QPBXTCRows.book_of_wf hX
      have hR : ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
          MFI.SupportedOn ((F.runAt γ ω L j).1.st.part.phys (Weak.base (F.runAt γ ω L j).1.st i))
            (ceval (cresEx (F.Pr γ ω) j (texCAt F γ ω L j) i)) := by
        intro i hi
        rw [w8d_ceval_cresEx]
        exact PX.WeakB.R_supp hV hX hi
      exact ⟨lj2_step _ (fun K A hA => w8c_conjTall_run F γ ω L j K hA)
          (lj2_pass (F.Pr γ ω) j hb ih.2 hR ih.1), noRef_step _⟩

/-- **`LJ2RunStmt` at every family with a legal run.** -/
theorem lj2Run_of_legal {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : LJ2RunStmt F γ :=
  fun L _ hω j => (lj2_texCAt h hω L j).1

/-- **W8: `ActWinR` at every family with a legal run, every cut family.** -/
theorem actWinR_of_legal {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (cut : CutFam F γ) : ActWinR F γ cut :=
  actWinR_of_LJ2 (lj2Run_of_legal h) cut

theorem actInWinsR_of_legal {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (cut : CutFam F γ) : ActInWinsR F γ cut :=
  actInWinsR_of_LJ2 (lj2Run_of_legal h) cut

end Run

end QRM7

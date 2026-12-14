import imbrie.DTG1Aux
import imbrie.I1FTens
import imbrie.I1FEmb
import imbrie.I1FRun
import imbrie.I1TCover
import imbrie.DTDefs
import imbrie.I1TAdmOp

/-! # QULfSplit · the local split agreement (worker QULf; log `QU_LF_log.md` §1)

Round of 2026-12-07 19:00, Item 3 (root locality), row `QULf`.

`QULocShell.lg_wf` and `QULocPass.lg_local` take T5's **global** split agreement
`I1TCover.SplitAgree par Y F gt` (the corrected split `splitT` equals `smear` on **every** operator).
Along the completed run of a row witness this is not available: upstream proves it only at gates one
(`DT.splitAgree_of_DT`, `AllOne`), and births whose box leaves `Q` may have gate `< 1`; with such a core
as a control of a younger core the global agreement fails (`I1WTSmear.not_splitAgree_T`,
`judge_split_definitions.md` §4.2). What the pass needs is the agreement at the records booked inside
`Km` only. It is proved here from DT's frame invariants (`DT.FrameRes`, which upstream proves along
`wRunC` at every `I1Geom.Adm` history with no hypothesis on the gates) and gate one at the cores that
meet the booking:

* `tcore_fix`, `tlist_eq`: a core whose table is local off `U` and whose quantum interval misses `U`
  acts as the identity on operators local on `U`, whatever its gate (`Far`);
* `fake`, `modC`, `frameRes_mod`: the cores far from `U` replaced by **fake cores** (gate one, table
  `V^* code_B V` with an injective code of the labels on `B`, `g = 1/2`) keep `DT.FrameRes`;
* `tmapL_pinch_one`: at gates one, `TmapL (V^* M V) = V^* pinch(M) V` for a `FrameRes` list
  (the content of `DT.splitAgree_of_DT'`, at the level of the list);
* **`tmapL_local`**, **`splitT_local`**: the corrected split of an operator local on the cells `U` of
  a booking is its pinching, given `FrameRes`, (F-a), the guards of the cores inside cells, `B ⊆ S`,
  and gate one at the cores meeting `U`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfSplit

open Matrix MBL PX PX.PW PX.RS I1FTens I1FEmb I1FRun I1TCover PX.DT

variable {L : ℕ}

/-! ## 1. Far cores act trivially -/

/-- **A core far from `U`**: Hermitian table local off `U`, quantum interval off `U`. -/
structure Far (U : Finset (Fin L)) (P : I1FRun.Core L) : Prop where
  herm : P.K.IsHermitian
  loc : Loc Uᶜ P.K
  disj : Disjoint P.B U

/-- A far core fixes every operator local on `U`, whatever its gate. -/
theorem tcore_fix (par : I1FRun.Params) {U : Finset (Fin L)} {P : I1FRun.Core L} (hP : Far U P)
    {A : Op L} (hA : Loc U A) : Tcore par P A = A := by
  have hc : Commute A P.K := hA.commute hP.loc disjoint_compl_right
  have h1 : I1FCalc.adFun P.K (fun x => (par.ψ (x / P.g) : ℂ)) A = A := by
    rw [I1FSplit.adFun_of_commute _ hP.herm hc]
    simp [par.ψ_zero]
  have h2 : tau P.B A = A :=
    tau_eq_self (hA.mono fun i hi => Finset.mem_compl.2 (Finset.disjoint_right.mp hP.disj hi))
  unfold Tcore
  rw [h1, h2, ← add_smul]
  have e : ((P.χ : ℂ) + ((1 - P.χ : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [e, one_smul]

/-- **Two lists that differ only at positions where both cores are far from `U`** give the same
`Tlist` on operators local on `U`, if every core of the first list is far or has its table local on
`U` (then `U` is kept along the list, `I1FSplit.Tcore_loc`). -/
theorem tlist_eq (par : I1FRun.Params) {U : Finset (Fin L)} :
    ∀ {cl cl' : List (I1FRun.Core L)},
      List.Forall₂ (fun P P' => P = P' ∨ (Far U P ∧ Far U P')) cl cl' →
      (∀ P ∈ cl, Loc U P.K ∨ Far U P) → ∀ A, Loc U A → Tlist par cl A = Tlist par cl' A := by
  intro cl cl' h
  induction h with
  | nil => intro _ A _; rfl
  | @cons P P' cl cl' hPP _ ih =>
    intro hl A hA
    show Tlist par cl (Tcore par P A) = Tlist par cl' (Tcore par P' A)
    have hl' : ∀ Q ∈ cl, Loc U Q.K ∨ Far U Q := fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
    rcases hPP with rfl | ⟨hF, hF'⟩
    · have hT : Loc U (Tcore par P A) := by
        rcases hl P List.mem_cons_self with hK | hF
        · exact I1FSplit.Tcore_loc par P hK hA
        · rw [tcore_fix par hF hA]
          exact hA
      exact ih hl' _ hT
    · rw [tcore_fix par hF hA, tcore_fix par hF' hA]
      exact ih hl' A hA

/-! ## 2. Fake cores -/

/-- An injective real code of the labels on `B` (distinct labels differ by at least `1`). -/
def code (B : Finset (Fin L)) (z : Config L) : ℝ := ((Fintype.equivFin (Cfg B) (rs B z) : ℕ) : ℝ)

theorem code_congr {B : Finset (Fin L)} {z z' : Config L} (h : ∀ i ∈ B, z i = z' i) :
    code B z = code B z' := by
  have e : rs B z = rs B z' := funext fun i => h i.1 i.2
  unfold code
  rw [e]

theorem code_sep {B : Finset (Fin L)} {z z' : Config L} (h : rs B z ≠ rs B z') :
    1 ≤ |code B z - code B z'| := by
  have hne : (Fintype.equivFin (Cfg B) (rs B z) : ℕ) ≠ (Fintype.equivFin (Cfg B) (rs B z') : ℕ) :=
    fun he => h ((Fintype.equivFin (Cfg B)).injective (Fin.ext he))
  unfold code
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : ((Fintype.equivFin (Cfg B) (rs B z) : ℕ) : ℝ) + 1 ≤
        ((Fintype.equivFin (Cfg B) (rs B z') : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : ((Fintype.equivFin (Cfg B) (rs B z') : ℕ) : ℝ) + 1 ≤
        ((Fintype.equivFin (Cfg B) (rs B z) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The diagonal of the code is local on `B`. -/
theorem loc_code (B : Finset (Fin L)) : Loc B (diagonal fun z => ((code B z : ℝ) : ℂ)) := by
  apply loc_of_entry
  · intro s t h j _
    by_contra hst
    apply h
    rw [diagonal_apply_ne]
    intro e
    exact hst (by rw [e])
  · intro s t j hj b b'
    have hiff : Function.update s j b = Function.update t j b ↔
        Function.update s j b' = Function.update t j b' := by
      constructor
      · intro h
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · have := congrFun h i
          simpa [Function.update_of_ne hi] using this
      · intro h
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · have := congrFun h i
          simpa [Function.update_of_ne hi] using this
    have hc : code B (Function.update s j b) = code B (Function.update s j b') :=
      code_congr fun i hi => by
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        simp [Function.update_of_ne hij]
    simp only [diagonal_apply]
    by_cases h1 : Function.update s j b = Function.update t j b
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), hc]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hiff.2 h)]

/-- **The fake core** of `P` for the frame `V`: same `B`, `S`; table `V^* code_B V`; `g = 1/2`; gate one. -/
def fake (V : Op L) (P : I1FRun.Core L) : I1FRun.Core L :=
  ⟨P.B, P.S, star V * diagonal (fun z => ((code P.B z : ℝ) : ℂ)) * V, 1 / 2, 1⟩

/-- A core meeting `U` is kept; a core missing `U` is replaced by its fake core. -/
def modC (U : Finset (Fin L)) (V : Op L) (P : I1FRun.Core L) : I1FRun.Core L :=
  if (P.B ∩ U).Nonempty then P else fake V P

theorem modC_B (U : Finset (Fin L)) (V : Op L) (P : I1FRun.Core L) : (modC U V P).B = P.B := by
  unfold modC
  split_ifs <;> rfl

/-- The diagonal entries of the tables of the modified list. -/
def modE (U : Finset (Fin L)) (cl : List (I1FRun.Core L)) (e : ℕ → Config L → ℝ) (k : ℕ)
    (z : Config L) : ℝ :=
  if h : k < cl.length then (if ((cl[k]'h).B ∩ U).Nonempty then e k z else code (cl[k]'h).B z)
  else e k z

theorem freeL_map {cl : List (I1FRun.Core L)} {f : I1FRun.Core L → I1FRun.Core L}
    (hf : ∀ P, (f P).B = P.B) : freeL (cl.map f) = freeL cl := by
  unfold freeL
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_map, hf]

theorem pre_map {cl : List (I1FRun.Core L)} {f : I1FRun.Core L → I1FRun.Core L}
    (hf : ∀ P, (f P).B = P.B) : ∀ k, pre (cl.map f) k = pre cl k
  | 0 => freeL_map hf
  | k + 1 => by
    show pre (cl.map f) k ∪ (((cl.map f)[k]?).map I1FRun.Core.B).getD ∅ =
      pre cl k ∪ ((cl[k]?).map I1FRun.Core.B).getD ∅
    have e : (I1FRun.Core.B ∘ f) = I1FRun.Core.B := funext hf
    rw [pre_map hf k, List.getElem?_map, Option.map_map, e]

theorem modC_near {U : Finset (Fin L)} {V : Op L} {P : I1FRun.Core L} (hn : (P.B ∩ U).Nonempty) :
    modC U V P = P := ite_eq_left hn

theorem modC_far {U : Finset (Fin L)} {V : Op L} {P : I1FRun.Core L} (hn : ¬ (P.B ∩ U).Nonempty) :
    modC U V P = fake V P := ite_eq_right hn

theorem modE_near {U : Finset (Fin L)} {cl : List (I1FRun.Core L)} {e : ℕ → Config L → ℝ} {k : ℕ}
    (hk : k < cl.length) (hn : ((cl[k]'hk).B ∩ U).Nonempty) : modE U cl e k = e k := by
  funext z
  unfold modE
  rw [dite_eq_left hk, ite_eq_left hn]

theorem modE_far {U : Finset (Fin L)} {cl : List (I1FRun.Core L)} {e : ℕ → Config L → ℝ} {k : ℕ}
    (hk : k < cl.length) (hn : ¬ ((cl[k]'hk).B ∩ U).Nonempty) :
    modE U cl e k = code (cl[k]'hk).B := by
  funext z
  unfold modE
  rw [dite_eq_left hk, ite_eq_right hn]

/-- **The modified list keeps `DT.FrameRes`.** -/
theorem frameRes_mod {V : Op L} {cl : List (I1FRun.Core L)} {e : ℕ → Config L → ℝ}
    (h : FrameRes V cl e) (U : Finset (Fin L)) :
    FrameRes V (cl.map (modC U V)) (modE U cl e) := by
  have hB : ∀ P, (modC U V P).B = P.B := modC_B U V
  have hpre := pre_map (cl := cl) hB
  refine ⟨h.unit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact h.disj.imp fun hPQ => by rw [hB, hB]; exact hPQ
  · intro i hi
    rw [freeL_map hB] at hi
    exact h.free i hi
  · intro k hk
    rw [List.length_map] at hk
    unfold preProj
    rw [hpre k]
    exact h.atom k hk
  · intro k hk
    have hk' : k < cl.length := by simpa using hk
    have eg : (cl.map (modC U V))[k]'hk = modC U V (cl[k]'hk') := List.getElem_map _
    rw [eg]
    by_cases hn : ((cl[k]'hk').B ∩ U).Nonempty
    · rw [modC_near hn, modE_near hk' hn]
      exact h.K k hk'
    · rw [modC_far hn, modE_far hk' hn]
      rfl
  · intro k hk z z' hz
    have hk' : k < cl.length := by simpa using hk
    by_cases hn : ((cl[k]'hk').B ∩ U).Nonempty
    · rw [modE_near hk' hn]
      exact h.dep k hk' z z' fun i hi => hz i (by rw [hpre]; exact hi)
    · rw [modE_far hk' hn]
      refine code_congr fun i hi => hz i ?_
      rw [hpre, pre_succ hk']
      exact Finset.mem_union_right _ hi
  · intro k hk hχ
    have hk' : k < cl.length := by simpa using hk
    have eg : (cl.map (modC U V))[k]'hk = modC U V (cl[k]'hk') := List.getElem_map _
    rw [eg] at hχ ⊢
    by_cases hn : ((cl[k]'hk').B ∩ U).Nonempty
    · rw [modC_near hn] at hχ ⊢
      rw [modE_near hk' hn]
      exact h.gap k hk' hχ
    · rw [modC_far hn, modE_far hk' hn]
      refine ⟨by norm_num [fake], fun z z' hzz hne => ?_⟩
      have hrs : rs (cl[k]'hk').B z ≠ rs (cl[k]'hk').B z' := by
        intro hrs
        apply hne
        funext i
        by_cases hi : i ∈ (cl[k]'hk').B
        · exact congrFun hrs ⟨i, hi⟩
        · exact hzz i hi
      have h1 := code_sep hrs
      show |(1 / 2 : ℝ)| < _
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith

/-! ## 3. At gates one -/

/-- **At gates one, the split of a `FrameRes` list is the frame pinching** (`DT.splitAgree_of_DT'`
at the level of the list). -/
theorem tmapL_pinch_one (par : I1FRun.Params) {V : Op L} {cl : List (I1FRun.Core L)}
    {e : ℕ → Config L → ℝ} (h : FrameRes V cl e) (h1 : ∀ P ∈ cl, P.χ = 1) (M : Op L) :
    TmapL par cl (star V * M * V) = star V * PX.pinch M * V := by
  have hV := h.unit
  have hfix : ∀ z, Tadj par cl (Pz V z) = Pz V z := by
    intro z
    refine tadj_fix par cl fun P hP => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    refine ⟨h1 _ hP, ?_, ?_⟩
    · rw [h.K k hk]
      exact conj_diag_herm _
    · rw [h.K k hk]
      exact commute_conj_diag hV _ _
  have hdiag : ∀ z, DiagOn (freeL cl) (Pz V z) := by
    intro z
    refine I1KSplitAux.diagOn_of_commute fun i hi => ?_
    have hc : Commute V (Zs i) := h.free i hi
    have hcs : Commute (star V) (Zs i) := by
      have := hc.star_star
      rwa [show star (Zs i) = Zs i from (Zs_isHermitian i)] at this
    exact (hcs.mul_left (commute_wproj_Zs z i)).mul_left hc
  have htr : ∀ z (Φ : Op L), trace (Pz V z * TmapL par cl Φ) = trace (Pz V z * Φ) := by
    intro z Φ
    unfold TmapL
    rw [trace_Tlist_pair, hfix, ← I1KSplitAux.trace_pinch_pair,
      I1KSplitAux.pinch_of_diagOn (hdiag z)]
  have hY := blk_TmapL par h (star V * M * V)
  rw [eq_sum_of_blk hV (fun z z' hne => blk_end hY hne)]
  rw [pinchPX_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [htr]
  unfold Pz
  rw [conj_mul hV, trace_conj V hV, trace_wproj_mul, mul_smul_comm, smul_mul_assoc]

/-! ## 4. The local split agreement -/

/-- **The local split agreement for a list**: if `V^* M V` is local on `U`, every core meeting `U` has
its table local on `U` and gate one, and every core missing `U` is far from `U` with its fake table
local off `U`, then `TmapL (V^* M V) = V^* pinch(M) V`. -/
theorem tmapL_local (par : I1FRun.Params) {V : Op L} {cl : List (I1FRun.Core L)}
    {e : ℕ → Config L → ℝ} (h : FrameRes V cl e) {U : Finset (Fin L)} {M : Op L}
    (hM : Loc U (star V * M * V))
    (hnear : ∀ P ∈ cl, (P.B ∩ U).Nonempty → Loc U P.K ∧ P.χ = 1)
    (hfar : ∀ P ∈ cl, ¬ (P.B ∩ U).Nonempty →
      Far U P ∧ Loc Uᶜ (star V * diagonal (fun z => ((code P.B z : ℝ) : ℂ)) * V)) :
    TmapL par cl (star V * M * V) = star V * PX.pinch M * V := by
  have h' := frameRes_mod h U
  have h1 : ∀ P ∈ cl.map (modC U V), P.χ = 1 := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    unfold modC
    split_ifs with hn
    · exact (hnear Q hQ hn).2
    · rfl
  rw [← tmapL_pinch_one par h' h1 M]
  unfold TmapL
  rw [freeL_map (modC_B U V)]
  refine tlist_eq par ?_ ?_ _ (hM.pinch_mem)
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro P hP
    by_cases hn : (P.B ∩ U).Nonempty
    · left
      exact (ite_eq_left hn).symm
    · right
      have e1 : modC U V P = fake V P := ite_eq_right hn
      rw [e1]
      obtain ⟨hF, hloc⟩ := hfar P hP hn
      exact ⟨hF, ⟨conj_diag_herm _, hloc, hF.disj⟩⟩
  · intro P hP
    by_cases hn : (P.B ∩ U).Nonempty
    · exact Or.inl (hnear P hP hn).1
    · exact Or.inr (hfar P hP hn).1

/-- The cell `c` and the cells of a booking `bk ∌ c` are disjoint. -/
theorem cell_disj_phys {X : State L} {c : Fin X.part.n} {bk : Finset (Fin X.part.n)} (hc : c ∉ bk) :
    Disjoint (X.part.cell c) (X.part.phys bk) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [X.part.mem_phys, X.part.cellOf_eq hx1] at hx2
  exact hc hx2

/-- **The local split agreement at a state.** `splitT M = pinch M` for an operator `M` local on the
cells of a booking `bk`, given DT's resolution `FrameRes` of the frame, (F-a), the tables local on the
guards (`TabLoc`), every core's guard inside one cell and `B ⊆ S`, and gate one at every core meeting
the cells of `bk`. Nothing is asked at the cores away from `bk` (their gates may be anything). -/
theorem splitT_local (par : I1FRun.Params) {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (hres : FrameRes (Y.st.S : Op L) (coreList Y.st F gt) (eT Y.st F))
    (hA : I1VFrame.FA Y.st) (hTL : TabLoc Y.st F)
    (hgc : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ Y.st.part.cell c)
    (hK3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard)
    (bk : Finset (Fin Y.st.part.n)) {M : Op L} (hM : Loc (Y.st.part.phys bk) M)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, (c.1 ∩ Y.st.part.phys bk).Nonempty → c.2 = 1) :
    I1WTRun.splitT par Y.st F gt M = PX.pinch M := by
  set V : Op L := (Y.st.S : Op L) with hVdef
  set U : Finset (Fin L) := Y.st.part.phys bk with hUdef
  have hV := hres.unit
  have hM' : Loc U (star V * M * V) := I1TAdmOp.physLoc_of Y.st hA bk hM
  -- the cell of a core, and locality of its (fake) table
  have hcell : ∀ P ∈ coreList Y.st F gt, ∃ Pc ∈ F.cores, ∃ c : Fin Y.st.part.n,
      P = coreOfReg Y.st gt Pc ∧ (clip L Pc.iv).Nonempty ∧ clip L Pc.iv ⊆ Y.st.part.cell c ∧
      Loc (Y.st.part.cell c) P.K ∧
      Loc (Y.st.part.cell c) (star V * diagonal (fun z => ((code P.B z : ℝ) : ℂ)) * V) ∧
      Pc ∈ regIn (L := L) F := by
    intro P hP
    unfold coreList at hP
    obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
    obtain ⟨c, hc⟩ := hgc Pc hPcF hne
    have hBS : clip L Pc.iv ⊆ clip L Pc.guard := clip_mono (hK3 Pc hPcF)
    have hcp : Y.st.part.phys {c} = Y.st.part.cell c := by
      unfold Partition.phys
      exact Finset.singleton_biUnion
    have hwt : Loc (Y.st.part.phys {c}) (wtab Y.st (clip L Pc.iv)) := by
      rw [hcp]
      exact (hTL Pc hPc).mono hc
    have hfk : Loc (Y.st.part.phys {c}) (diagonal fun z => ((code (clip L Pc.iv) z : ℝ) : ℂ)) := by
      rw [hcp]
      exact (loc_code _).mono (hBS.trans hc)
    refine ⟨Pc, hPcF, c, rfl, hne, hBS.trans hc, ?_, ?_, hPc⟩
    · have := I1TAdmOp.physLoc_of Y.st hA {c} hwt
      rw [hcp] at this
      show Loc (Y.st.part.cell c) (tabSum Y.st (clip L Pc.iv))
      rw [tabSum_eq_phys_wtab]
      exact this
    · have := I1TAdmOp.physLoc_of Y.st hA {c} hfk
      rw [hcp] at this
      exact this
  have hT : TmapL par (coreList Y.st F gt) (star V * M * V) = star V * PX.pinch M * V := by
    refine tmapL_local par hres hM' ?_ ?_
    · intro P hP hn
      obtain ⟨Pc, hPcF, c, rfl, hne, hBc, hKc, -, -⟩ := hcell P hP
      obtain ⟨x, hx⟩ := hn
      have hxB := (Finset.mem_inter.1 hx).1
      have hxU := (Finset.mem_inter.1 hx).2
      have hcb : c ∈ bk := by
        rw [hUdef, Y.st.part.mem_phys, Y.st.part.cellOf_eq (hBc hxB)] at hxU
        exact hxU
      refine ⟨hKc.mono (Y.st.part.cell_subset_phys hcb), ?_⟩
      exact h1 _ (List.mem_map.mpr ⟨Pc, hPcF, rfl⟩) ⟨x, hx⟩
    · intro P hP hn
      obtain ⟨Pc, hPcF, c, rfl, hne, hBc, hKc, hfk, -⟩ := hcell P hP
      have hcb : c ∉ bk := by
        intro hcb
        obtain ⟨x, hx⟩ := hne
        exact hn ⟨x, Finset.mem_inter.2 ⟨hx, Y.st.part.cell_subset_phys hcb (hBc hx)⟩⟩
      have hd : Disjoint (Y.st.part.cell c) U := cell_disj_phys hcb
      have hsub : Y.st.part.cell c ⊆ Uᶜ := fun x hx =>
        Finset.mem_compl.2 (Finset.disjoint_left.mp hd hx)
      obtain ⟨k, hk, hkP⟩ := List.mem_iff_getElem.mp hP
      have hherm : (coreOfReg Y.st gt Pc).K.IsHermitian := by
        rw [← hkP, hres.K k hk]
        exact conj_diag_herm _
      refine ⟨⟨hherm, hKc.mono hsub, ?_⟩, hfk.mono hsub⟩
      exact Finset.disjoint_left.2 fun x hx hxU => hn ⟨x, Finset.mem_inter.2 ⟨hx, hxU⟩⟩
  show V * TmapL par (coreList Y.st F gt) (star V * M * V) * star V = PX.pinch M
  rw [hT]
  have hVs : V * star V = 1 := I1VFrame.S_mul_star Y.st
  calc V * (star V * PX.pinch M * V) * star V = (V * star V) * PX.pinch M * (V * star V) := by
        simp only [mul_assoc]
    _ = PX.pinch M := by rw [hVs, one_mul, mul_one]

end QULfSplit

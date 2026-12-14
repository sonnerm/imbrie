import imbrie.QRM7W7
import imbrie.QRL6V2
import imbrie.QRL6V2CLink
import imbrie.QRL6D
import imbrie.QRL6F
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W7G · M7 W7 TREE-LINK glue: `ZspanFamR` at the actual classification, from three structural leaves

Round of 2026-12-09 (third M7 round). New file; no existing file edited.

**Proved here (unconditionally).**
* `w7g_split_of_concl`: at a `gcons` node whose principal is an uncut split (`W7Split`), the node's principal
  position `q ++ [0]` is valid and `msub rootT (q ++ [0]) = σ.grade` (`QRL6V2CLink.shO_rootT`, `prin_split_facts`).
* `w7g_entry`: the per-entry charge data at `q ++ [0]` from the three leaves below.
* `zspanFamR_F3g`: `ZspanFamR (F3g Crec P qStar) γ (cutYO …) (kTg Crec) (clsW … zsQ₀ ps) (3/20)` for every `ps`,
  from `W7OwnStop`, `W7CrowdStmt`, `W7AntiStmt`; the counting (at most 3 copies per position: `ChainClockR`'s
  `wins.length ≤ 3` with `QRL6F.pfTagP_cnt`), the stop family (`QUY1Sharp.Stops23`) and the mass `3/20 n`
  (`QUTreeF3.wMass_F3g`) are proved.
* `budZspanR_F3g`: `BudZspanR` outright from the same three leaves (`budZspanR_of_fam`, `kTg_zspan_row`).

**Frozen leaves (what is NOT proved), all about an entry `e` of `tagPF` at `[0,0] ++ q` with a zero-span
(`zsStop₀`) tag, not the root.**
* `W7OwnStop`: `StopAt (q ++ [0])`. `zsStop₀ σ` says only that SOME occurrence `q'` of a shell with tag `σ` has
  `StopAt (q' ++ [0])`; the entry's own position `q` is the one that is charged. This follows from
  injectivity of occurrence positions in the tag (`W7OccInj`, `w7OwnStop_of_inj`), which is not proved
  (the same `σ` could in principle occur at two positions of `rootE`).
* `W7CrowdStmt`: if the principal of the node at `q` is not an uncut split (it is a crowd leaf, or the entry
  lies strictly inside a crowd leaf), then `q ++ [0]` is still a valid position and `σ.grade ≤ msub rootT (q ++ [0])`.
  In the crowd case `msub` is the leaf's RESET mass `Weak.reset ≤ grade`, so this is not automatic (verdict in the
  log: it genuinely needs an extra argument; for a crowded principal that is strictly paid below its grade it is
  false as stated, so the statement is a hypothesis on the classification, e.g. that such nodes are caught by
  prebirth). Entries strictly inside a crowd leaf would need the cut-aware exposure invariant (the crowded
  principal's note is cut by `cutYO`), which is not in `shE_of_tagP`.
* `W7AntiStmt`: principal positions of distinct zero-span entries of one term are prefix-incomparable (the
  cut-aware exposure: below an exposed principal's word, the record note is cut by `cutYO`, `w7_cut_of_stop`, so
  nothing below it is exposed).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6

/-! ## 1. The frozen leaves -/

section Leaves
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (θ : ℝ)

/-- The principal of the node at `q` is an uncut split `split false y`. -/
def W7Split (t : QUBxTree.AT) (q : List ℕ) : Prop :=
  ∃ d iv x y csT r, QUY1Tree.sub t q = some (.gcons d iv x (.split false y) csT r)

/-- **A zero-span entry**: a positioned row of the term `τ`, not the root's, whose tag is `zsStop₀`, at
`[0,0] ++ q`. -/
def W7Ent (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) (e : List ℕ × SInfo L × KRow) (q : List ℕ) : Prop :=
  e ∈ tagPF F γ ω τ ∧ rootInfo τ ≠ some e.2.1 ∧ QRL6V2.zsStop₀ F γ θ L ω j i t τ e.2.1 ∧ e.1 = [0, 0] ++ q

/-- **Leaf 1** (own position is a stop). -/
def W7OwnStop : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ (e : List ℕ × SInfo L × KRow) (q : List ℕ), W7Ent F γ θ L ω j i t τ e q →
        QPBXY.StopAt F γ θ L ω j i (q ++ [0])

/-- **Leaf 2** (the non-split principal: crowd leaf, or inside a crowd leaf). -/
def W7CrowdStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ (e : List ℕ × SInfo L × KRow) (q : List ℕ), W7Ent F γ θ L ω j i t τ e q →
        ¬ W7Split (QPBXY.rootT F γ L ω j i) q →
          (∃ y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) (q ++ [0]) = some y) ∧
            e.2.1.grade ≤ QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (q ++ [0])

/-- **Leaf 3** (principal positions of distinct zero-span entries are prefix-incomparable). -/
def W7AntiStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ (e e' : List ℕ × SInfo L × KRow) (q q' : List ℕ), W7Ent F γ θ L ω j i t τ e q →
        W7Ent F γ θ L ω j i t τ e' q' → q ≠ q' → ¬ (q ++ [0]) <+: (q' ++ [0])

/-- **Injectivity of occurrence positions in the tag** (sufficient for Leaf 1). -/
def W7OccInj : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (q q' : List ℕ) (σ : SInfo L),
    ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ → ShO (QPBXTCLink.rootE F γ L ω j i) [] q' σ → q = q'

variable {F γ cut θ}

/-- Leaf 1 from injectivity of occurrence positions. -/
theorem w7OwnStop_of_inj (hI : W7OccInj F γ) : W7OwnStop F γ cut θ := by
  intro L ω j i t _ τ hτ _ e q ⟨he, hr, ⟨q', hsh', hst⟩, hq⟩
  obtain ⟨q'', hq'', hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
  subst h1
  have := hI L ω j i q'' q' e.2.1 hsh hsh'
  subst this
  exact hst

end Leaves

/-! ## 2. Navigation: the split principal -/

theorem w7g_sub_leaf {t : QUBxTree.AT} {p : List ℕ} {k : QUBxTree.LK} {ms c : ℕ} {iv : Finset ℕ}
    (hp : QUY1Tree.sub t p = some (.leaf k ms c iv)) {a : ℕ} {r : List ℕ} :
    QUY1Tree.sub t (p ++ a :: r) = none := by
  rw [QUY1Tree.sub_append, hp]
  simp [QUY1Tree.sub, QUY1Tree.child]

theorem w7g_split_of_concl {L : ℕ} {t : QUBxTree.AT} {q : List ℕ} {σ : SInfo L}
    (hC : QRL6V2CLink.Concl t q σ) (hs : W7Split t q) :
    (∃ y, QUY1Tree.sub t (q ++ [0]) = some y) ∧ QUY1Tree.msub t (q ++ [0]) = σ.grade := by
  obtain ⟨d, iv, x, y, csT, r, hq⟩ := hs
  rcases hC with ⟨d', iv', x', pr, csT', r', hq', m, hm, hl⟩ | ⟨p', hp, hlt, k, ms, c, iv', hp'⟩
  · have e := Option.some.inj (hq.symm.trans hq')
    simp only [QUBxTree.AT.gcons.injEq] at e
    obtain ⟨-, -, -, hpr, -, -⟩ := e
    subst hpr
    rcases hl with ⟨y', b, hy, hT⟩ | ⟨ms, hpr, -⟩
    · have hyy : y' = y := by simpa using hy.symm
      subst hyy
      obtain ⟨h0, -, -, hmsub, -, -⟩ := QRL6V2CLink.prin_split_facts hq' hm hT
      exact ⟨⟨_, h0⟩, hmsub⟩
    · cases hpr
  · exfalso
    obtain ⟨r0, rfl⟩ := hp
    rcases r0 with _ | ⟨a, r0⟩
    · simp at hlt
    · rw [w7g_sub_leaf hp'] at hq
      cases hq

/-! ## 3. The per-entry charge -/

section Entry
variable {F : RuleFam} {γ θ : ℝ} {cut : CutFam F γ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **The charge data of one zero-span entry**: its principal position is a stop, valid, and carries the
grade. -/
theorem w7g_entry (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hO : W7OwnStop F γ cut θ) (hC : W7CrowdStmt F γ cut θ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    {e : List ℕ × SInfo L × KRow} {q : List ℕ} (hE : W7Ent F γ θ L ω j i t τ e q) :
    QPBXY.StopAt F γ θ L ω j i (q ++ [0]) ∧
      (∃ y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) (q ++ [0]) = some y) ∧
      e.2.1.grade ≤ QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (q ++ [0]) := by
  refine ⟨hO L ω j i t hf τ hτ hne e q hE, ?_⟩
  by_cases hs : W7Split (QPBXY.rootT F γ L ω j i) q
  · obtain ⟨he, hr, -, hq⟩ := hE
    obtain ⟨q'', hq'', hsh⟩ := QRL6G.tagPF_shO hτ he hr
    have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
    subst h1
    have hc := QRL6V2CLink.shO_rootT h hf.1 hsh
    obtain ⟨hv, hm⟩ := w7g_split_of_concl hc hs
    exact ⟨hv, hm.symm.le⟩
  · exact hC L ω j i t hf τ hτ hne e q hE hs

end Entry

/-! ## 4. The classification: a zero-span copy carries `zs` -/

theorem w7g_clsNW_zspan {L : ℕ} {H : List PX.FH.BirthRec} {rt : Option (SInfo L)}
    {tl : List (SInfo L × KRow)} {rs : List KRow} {zs ps : Prop} {pr : ClsPar}
    {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}
    (h : clsNW H rt tl rs zs ps pr tg σ = some .zspan) : rt ≠ some σ ∧ zs := by
  unfold clsNW at h
  by_cases h1 : rt = some σ
  · simp [h1] at h
  by_cases h2 : PrebN H σ ∨ ps
  · simp [h1, h2] at h
  by_cases h3 : zs
  · exact ⟨h1, h3⟩
  · simp only [h1, h2, h3, ite_false] at h
    split_ifs at h <;> simp at h

theorem w7g_eff_zspan {F : RuleFam} {γ : ℝ} {k : YConsts} {pr : ClsPar} {zs ps : ZsO F γ} {L : ℕ}
    {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    {σ : SInfo L} (h : effF (i := i) (t := t) k (clsW F γ pr zs ps) τ σ = some .zspan) :
    rootInfo τ ≠ some σ ∧ zs L ω j i t τ σ := by
  change effC k (clsW F γ pr zs ps L ω j i t τ σ) σ = some .zspan at h
  rw [effC_some_iff k (by decide)] at h
  exact w7g_clsNW_zspan h.2.2

/-! ## 5. `ZspanFamR` at `F3g` -/

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`ZspanFamR` at the actual classification** (`W = 3q₀ = 3/20`), from the three frozen leaves. -/
theorem zspanFamR_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hC : W7CrowdStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hA : W7AntiStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    ZspanFamR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) (3 / 20) := by
  intro L ω j i t hf τ hτ hne
  have hleg := QXFinal.legal_X P.densityBound hγ
  set tl := tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ with htl
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd = tl :=
    QRL6F.pfTagP_map_snd _ _ τ []
  have hlen : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length = tl.length := by
    rw [← hmap]; simp
  have hw := (QRL6D.chainClockR (F3g Crec P QUConst.qStar) γ
    (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne).1
  -- the positioned row of each copy
  have hget : ∀ x : Fin tl.length, ∃ e, (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧
      e.2 = tl.get x := by
    intro x
    have h1 : tl[x.val]? = some (tl.get x) := by simp
    have h2 : tl[x.val]? = ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd)[x.val]? := by
      rw [hmap]
    rw [h2, List.getElem?_map] at h1
    obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨e, he, he2⟩
  set pos : Fin tl.length → List ℕ := fun x =>
    (((tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]?).map fun e => e.1.drop 2 ++ [0]).getD [] with hpos
  set S := clsSet tl (effF (i := i) (t := t) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) τ) .zspan with hS
  -- the data of every zero-span copy
  have key : ∀ x ∈ S, ∃ (e : List ℕ × SInfo L × KRow) (q : List ℕ),
      (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧ pos x = q ++ [0] ∧
      W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q ∧
      QPBXY.StopAt (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i (q ++ [0]) ∧
      (∃ y, QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = some y) ∧
      gr tl x ≤ QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := by
    intro x hx
    obtain ⟨e, he, he2⟩ := hget x
    have hx' : effF (i := i) (t := t) (QPBXY.kTg Crec)
        (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) τ
        (tl.get x).1 = some .zspan := (Finset.mem_filter.mp hx).2
    obtain ⟨hr, hz⟩ := w7g_eff_zspan hx'
    have hemem : e ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ := List.mem_of_getElem? he
    have e21 : e.2.1 = (tl.get x).1 := by rw [he2]
    rw [← e21] at hr hz
    obtain ⟨q, hq, -⟩ := QRL6G.tagPF_shO hτ hemem hr
    have hE : W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q := ⟨hemem, hr, hz, hq⟩
    obtain ⟨h1, h2, h3⟩ := w7g_entry hleg hO hC hf hτ hne hE
    refine ⟨e, q, he, ?_, hE, h1, h2, ?_⟩
    · simp only [hpos, he, Option.map_some, Option.getD_some, hq]
      simp
    · unfold gr
      rw [← e21]; exact h3
  refine ⟨S.image pos, pos, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, q, -, hp, -, -, -, h3⟩ := key x hx
    exact ⟨Finset.mem_image_of_mem _ hx, by rw [hp]; exact h3⟩
  · intro f hf'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨e0, q0, he0, hp0, hE0, -⟩ := key x0 hx0
    have hcnt := QRL6F.pfTagP_cnt _ _ τ [] hw ([0, 0] ++ q0)
    have hfin := QRL6F.pfCard_fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ)
      (fun a => a.1 = [0, 0] ++ q0)
    have hlt : ∀ x : Fin tl.length, x.val < (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length :=
      fun x => by rw [hlen]; exact x.2
    have hmem : ∀ x ∈ S.filter (fun x => pos x = pos x0),
        ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get (⟨x.val, hlt x⟩ :
          Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length)).1 = [0, 0] ++ q0 := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, q, he, hp, hE, -⟩ := key x hxS
      rw [hp, hp0] at hxp
      have hq : q = q0 := List.append_cancel_right hxp
      subst hq
      have : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).get ⟨x.val, hlt x⟩ = e := by
        simpa [List.getElem?_eq_getElem (hlt x)] using he
      rw [this]; exact hE.2.2.2
    calc (S.filter fun x => pos x = pos x0).card
        ≤ (Finset.univ.filter fun v : Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length =>
            ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get v).1 = [0, 0] ++ q0).card :=
          Finset.card_le_card_of_injOn (fun x => (⟨x.val, hlt x⟩ :
            Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length))
            (fun x hx => by
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
              exact hmem x hx)
            (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      _ ≤ 3 := by
        have h2 : List.countP (fun a : List ℕ × SInfo L × KRow =>
            @decide (a.1 = [0, 0] ++ q0) (Classical.propDecidable _))
            (tagPF (F3g Crec P QUConst.qStar) γ ω τ) ≤ 3 := by convert hcnt
        convert hfin.le.trans h2
  · refine le_trans (QUTreeF3.wMass_F3g (Crec := Crec) P QUConst.qStar hγ hf
      (Fs := S.image pos) ⟨?_, ?_, ?_⟩) le_rfl
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, -, h2, -⟩ := key x hx
      rw [hp']; exact h2
    · intro p hp p' hp' hne' hpre
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨e, q, -, hp1, hE, -⟩ := key x hx
      obtain ⟨e', q', -, hp2, hE', -⟩ := key x' hx'
      rw [hp1, hp2] at hne' hpre
      exact hA L ω j i t hf τ hτ hne e e' q q' hE hE' (fun h => hne' (by rw [h])) hpre
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, h1, -⟩ := key x hx
      rw [hp']; exact h1

/-- **`BudZspanR` at `F3g`**, from the three frozen leaves. -/
theorem budZspanR_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hC : W7CrowdStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hA : W7AntiStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    BudZspanR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  budZspanR_of_fam (by norm_num [QPBXY.kTg, QPBXY.kT]) (by norm_num)
    (kTg_zspan_row Crec).1 (zspanFamR_F3g P hγ KA p' ps hO hC hA)

end Main

end QRM7

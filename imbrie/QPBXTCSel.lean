import imbrie.QPBXTCStruct
import imbrie.QPBXTCRows
import imbrie.QUConst
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRec
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QUCovWeight
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QUY2Erase

/-! # QPBXTCSel · DR-SEL (C8) at the corrected cut `cutYG`: budget rows proved, reduction

Round QA (2026-12-08), package **C8 DR-SEL, Type II**; log `QP_TCSEL_log.md`, resume notes
`handoff_TCSEL.md`.

**Target.** The field `QPBXTCStop.RemainingNowG.dr_sel`, i.e. `QPBXTCStop.DRSelStmtCx` at
`F3 P qStar`, cut `cutYG … (2/3)`, `T3 P qStar`, `cBX qStar`: per capped shell pivots `pv`; per
surviving term a node selection `keep` with erased grade `Σ ers ≤ C_E n`, `#ers ≤ V n`, and DR's
`KeptRowsDR` for the record.

**What is proved here (no hypothesis beyond the named pieces).**
* `copiesOf`: the inverse copies of a term (one per row of every exposed shell node, grade and
  status of the node); `ersOf_eq`: `ersOfC keep τ = erasedN (copiesOf keep (toL τ))`, so DR-SEL's
  budget is QUY2's (9.1) object.
* **Per node at most three rows** (`rows_le_three`): every exposed node is a run-state shell
  (`QPBXTCStruct.clt_root`), its windows are `depths t` (`≤ 3`), and `mtrans` keeps `≤ 3`.
* **Node count from TREE-LINK** (`nodes_le_of_TL`): under `TL` every exposed shell of the principal's
  expression sits at a distinct `gcons` position of the root's actual tree (connector colleagues
  included: `AT.gens` counts them, `AT.mass` adds them), so a term has at most `gens + 1` exposed
  nodes (the `+1` is the root shell, whose own connectors are opaque `.tex`).
* **Budget rows** (`budget_of_ycert`): from TREE-LINK and a Y certificate `QUY2Erase.YCert` of the
  copies, `#copies ≤ V_T n` (`QUY2Count.copies_le_F3_of_len`, `V_T = 3/22 + 51/266`), hence
  `#ers ≤ V_T n ≤ V n` and `Σ ers ≤ C_E(k_T, V_T) n ≤ (C_E − 124) n` (`CE_VcT_slack`).
  **The connector-exposed copies do not eat the `0.16` slack**: that slack is `C_E(k_T, V)` at
  `V = 317/266`; the copies of an exposed-connector term are counted by `V_T`, and
  `C_E(k_T, V_T) = 34138.48`.
* **Assembly** `drSel_of_pieces` / headline `drSel_F3G`: DR-SEL at the corrected cut from
  `TreeLinkStmtCG` (C5, frozen elsewhere) and `SelCertStmt` (Y certificate + DR certificate, frozen
  here), with the Y half `YDelStmt` along an interface predicate `Adm`.
* **Sanity.** `yDel_keepAll`: the Y half alone is trivial at keep-all (no erased copy), so all
  content of `SelCertStmt` at keep-all sits in DR's certificate; `ycert_nil` the same for no copies.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QPBXTCSel

open CLEx QUCovWeight

/-! ## 1. The copies of a term -/

section Copies
variable {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)

/-- The inverse copies of a node list: one per row, with the node's grade, window and status. -/
def nodeCopies (keep : SInfo L → Bool) (l : List (SInfo L × List KRow)) : List Copy :=
  l.flatMap fun p => p.2.map fun h => (⟨val h, p.1.δ, p.1.grade, keep p.1⟩ : Copy)

/-- **The inverse copies of a labeled term** under a node selection. -/
def copiesOf (keep : SInfo L → Bool) (τ : LEx L) : List Copy :=
  nodeCopies val keep (shellRows plusAt val τ)

theorem erasedN_nodeCopies (keep : SInfo L → Bool) :
    ∀ l : List (SInfo L × List KRow), erasedN (nodeCopies val keep l) =
      l.flatMap fun p => (p.2.filter fun _ => !keep p.1).map fun _ => p.1.grade
  | [] => rfl
  | p :: l => by
      have ih := erasedN_nodeCopies keep l
      unfold nodeCopies erasedN at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.map_append, ih]
      congr 1
      cases keep p.1 <;> simp [List.filter_map, Function.comp_def]

/-- **The erased grades of a selection are QUY2's `erasedN` of the copies.** -/
theorem erasedOf_eq (keep : SInfo L → Bool) (τ : LEx L) :
    erasedOf plusAt val (fun σ _ => keep σ) τ = erasedN (copiesOf plusAt val keep τ) := by
  unfold erasedOf copiesOf
  rw [erasedN_nodeCopies]

theorem length_nodeCopies (keep : SInfo L → Bool) :
    ∀ l : List (SInfo L × List KRow),
      (nodeCopies val keep l).length = (l.map fun p => p.2.length).sum
  | [] => rfl
  | p :: l => by
      have ih := length_nodeCopies keep l
      unfold nodeCopies at ih ⊢
      rw [List.flatMap_cons, List.length_append, ih]
      simp

theorem sum_length_le_three :
    ∀ l : List (SInfo L × List KRow), (∀ p ∈ l, p.2.length ≤ 3) →
      (l.map fun p => p.2.length).sum ≤ 3 * l.length
  | [] , _ => by simp
  | p :: l, h => by
      have h1 := h p List.mem_cons_self
      have h2 := sum_length_le_three l fun p hp => h p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem length_erasedN_le (cs : List Copy) : (erasedN cs).length ≤ cs.length := by
  unfold erasedN
  rw [List.length_map]
  exact List.length_filter_le _ _

end Copies

/-! ## 2. At most three rows per exposed node -/

section Three
variable {L : ℕ}

/-- `mtrans` keeps at most three rows. -/
theorem length_mtrans_le (val : KRow → ℝ) :
    ∀ l : List KRow, l.length ≤ 3 → (mtrans val l).length ≤ 3 := by
  intro l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans]
  · simp only [mtrans]
    split_ifs <;> simp
  · simp only [mtrans]
    split_ifs <;> simp
  · simp only [mtrans]
    generalize hf : [a, b, c].filter (fun h => decide (val h ≠ 0)) = f
    have hlen : f.length ≤ 3 := by
      rw [← hf]; exact (List.length_filter_le _ _).trans (by simp)
    rcases f with _ | ⟨x, _ | ⟨y, _ | ⟨z, f⟩⟩⟩
    · simp
    · simp
    · simp
    · exact hlen
  · simp only [List.length_cons] at hl
    omega

/-- Every pair of `shellRows` is a node with its transferred rows. -/
theorem shellRows_form (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ : LEx L, ∀ p ∈ shellRows plusAt val τ, ∃ z z', p.2 = mtrans val (krows p.1 plusAt z z')
  | .opq _, p, hp => by simp [shellRows] at hp
  | .un k S z z' a, p, hp => by
      simp only [shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact shellRows_form plusAt val a p hp
      · cases k with
        | shell σ c κ ps ns =>
            simp only [List.mem_singleton] at hp
            subst hp
            exact ⟨z, z', rfl⟩
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, p, hp => by
      simp only [shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact shellRows_form plusAt val a0 p hp
      · exact shellRows_form plusAt val (as k) p hp

theorem depths_length_le {ι : Type} (t : ShellIx ι) : (depths t).length ≤ 3 := by
  cases t <;> simp [depths]

/-- A run-state shell has at most three windows. -/
theorem runSh_wins {F : RuleFam} {γ : ℝ} {ω : Disorder} {σ : SInfo L}
    {κ0 : Config L → Config L → ℝ} {n : ℕ} {nums : Fin n → NumD L}
    (h : QPBXTCStruct.RunSh F γ ω L σ κ0 n nums) : σ.wins.length ≤ 3 := by
  obtain ⟨j', i, t, rfl, -⟩ := h
  simpa [sinfo] using depths_length_le t

/-- `CLT` gives `CAll` for any consequence of the tag predicate. -/
theorem cAll_of_clt {Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop}
    {SO : SInfo L → Prop} (hS : ∀ σ κ0 n nums, Sh σ κ0 n nums → SO σ) :
    ∀ τ : CLEx L, QPBXTCStruct.CLT Sh τ → QPBXTCRows.CAll SO τ
  | .opq _, _ => trivial
  | .un k S z z' a, h => by
      refine ⟨?_, cAll_of_clt hS a h.2⟩
      cases k with
      | shell σ c κ n cs => exact absurd rfl (h.1 σ c κ n cs)
      | _ => trivial
  | .word _ _ _ _ a0 _ _ _ _ as, h => ⟨cAll_of_clt hS a0 h.1, fun k => cAll_of_clt hS (as k) (h.2 k)⟩
  | .shell σ _ κ0 _ _ _ a0 _ nums _ _ _ as, h =>
      ⟨hS σ κ0 _ nums h.1.2, cAll_of_clt hS a0 h.2.1, fun k => cAll_of_clt hS (as k) (h.2.2 k)⟩

/-- **Every exposed node of a term of the root has at most three rows.** -/
theorem rows_le_three (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) (cut : Note L → Bool)
    (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (τ : CLEx L) (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    ∀ p ∈ shellRows plusAt val (toL τ), p.2.length ≤ 3 := by
  intro p hp
  have hclt := QPBXTCStruct.clt_root F γ ω L cut j i t τ hτ
  have hall : QPBXTCRows.CAll (fun σ : SInfo L => σ.wins.length ≤ 3) τ :=
    cAll_of_clt (fun σ κ0 n nums h => runSh_wins h) τ hclt
  have h1 := (QPBXTCRows.shellRows_toL plusAt val _ τ hall p hp).1
  obtain ⟨z, z', hz⟩ := shellRows_form plusAt val (toL τ) p hp
  rw [hz]
  refine length_mtrans_le val _ ?_
  simpa [krows] using h1

end Three

/-! ## 3. The node count from TREE-LINK -/

section Count
variable {L : ℕ}

/-- **The exposed shells of an expression** under a cut (what `labelingsC` descends into). -/
def nSh (cut : Note L → Bool) : CEx L → ℕ
  | .tex _ => 0
  | .leaf _ _ => 0
  | .res .. => 0
  | .pinch e => nSh cut e
  | .offd e => nSh cut e
  | .conj _ e => nSh cut e
  | .note m e => if cut m then 0 else nSh cut e
  | .word _ s _ sh => nSh cut s + ∑ k, nSh cut (sh k)
  | .shell _ _ _ p _ _ cs => 1 + nSh cut p + ∑ k, nSh cut (cs k)

theorem length_flatten_ofFn {α : Type} {m : ℕ} (f : Fin m → List α) :
    (List.ofFn f).flatten.length = ∑ k, (f k).length := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **Every labeling has exactly `nSh` exposed nodes.** -/
theorem length_shellRows_labelingsC (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (cut : Note L → Bool) :
    ∀ e : CEx L, ∀ τ ∈ labelingsC (stdPlanC cut) e,
      (shellRows plusAt val (toL τ)).length = nSh cut e
  | .tex e, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; simp [toL, shellRows, nSh]
  | .leaf k X, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; simp [toL, shellRows, nSh]
  | .res lg e n sh D, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; simp [toL, shellRows, nSh]
  | .pinch e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, shellRows, nSh, length_shellRows_labelingsC plusAt val cut e b hb]
  | .offd e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, shellRows, nSh, length_shellRows_labelingsC plusAt val cut e b hb]
  | .conj T e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, shellRows, nSh, length_shellRows_labelingsC plusAt val cut e b hb]
  | .note m e, a, ha => by
      by_cases hc : cut m = true
      · simp only [labelingsC, stdPlanC, hc, ite_true, List.mem_singleton] at ha
        subst ha
        simp [toL, shellRows, nSh, hc]
      · simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        simp [toL, shellRows, nSh, hc, length_shellRows_labelingsC plusAt val cut e b hb]
  | .word c s m sh, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      have hk : ∀ k, (shellRows plusAt val (toL (f k).2)).length = nSh cut (sh k) := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact length_shellRows_labelingsC plusAt val cut (sh k) b hb
      simp only [toL, shellRows, List.length_append, length_flatten_ofFn, nSh,
        length_shellRows_labelingsC plusAt val cut s a0 ha0, hk]
  | .shell σ c κ0 p n nums cs, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      have hk : ∀ k, (shellRows plusAt val (toL (f k).2)).length = nSh cut (cs k) := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact length_shellRows_labelingsC plusAt val cut (cs k) b hb
      simp only [toL, shellRows, List.length_append, length_flatten_ofFn, nSh,
        length_shellRows_labelingsC plusAt val cut p a0 ha0, hk, List.length_singleton]
      omega

open QUBxTree QUY1Tree

theorem sub_append (t : AT) (p : List ℕ) (k : ℕ) :
    sub t (p ++ [k]) = (sub t p).bind fun y => child y k := by
  induction p generalizing t with
  | nil => simp [sub]
  | cons i p ih =>
      simp only [List.cons_append, sub]
      rw [Option.bind_assoc]
      congr 1
      funext c
      exact ih c

theorem sub_child {t y : AT} {p : List ℕ} (hp : sub t p = some y) (k : ℕ) :
    sub t (p ++ [k]) = child y k := by
  rw [sub_append, hp]
  rfl

theorem sum_ofFn_map {m : ℕ} (g : CEx L → ℕ) (sh : Fin m → CEx L) :
    ((List.ofFn sh).map g).sum = ∑ k, g (sh k) := by
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

mutual
/-- **TREE-LINK bounds the exposed shells by the colleagues of the tree position.** -/
theorem nSh_le_of_TL {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {e : CEx L}, TL t cut Cls p e → ∀ {y : AT}, sub t p = some y →
      nSh cut e ≤ y.gens
  | _, _, .noteCut hc _, _, _ => by simp [nSh, hc]
  | _, _, .note hc h _, _, hy => by
      simpa [nSh, hc] using nSh_le_of_TL h hy
  | _, _, .conj h, _, hy => by simpa [nSh] using nSh_le_of_TL h hy
  | _, _, .start _, _, _ => by simp [nSh]
  | _, _, .table _, _, _ => by simp [nSh]
  | _, _, .res _, _, _ => by simp [nSh]
  | _, _, .pinch hs h, _, hy => by
      rw [hs] at hy
      cases hy
      have := nSh_le_of_TL h (sub_child hs 0)
      simpa [nSh, AT.gens] using this
  | _, _, .offd hs h, _, hy => by
      rw [hs] at hy
      cases hy
      have := nSh_le_of_TL h (sub_child hs 0)
      simpa [nSh, AT.gens] using this
  | _, _, .crowd _ hc, _, _ => by simp [nSh, hc]
  | _, _, .word (sh := sh) hs hseed hcols, _, hy => by
      rw [hs] at hy
      cases hy
      have h1 := nSh_le_of_TL hseed (sub_child hs 0)
      have h2 := nSh_le_of_TLG hcols (sub_child hs 1)
      rw [sum_ofFn_map] at h2
      simp only [nSh, AT.gens]
      omega
theorem nSh_le_of_TLG {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {l : List (CEx L)}, TLG t cut Cls p l → ∀ {y : AT}, sub t p = some y →
      (l.map (nSh cut)).sum ≤ y.gens
  | _, _, .nil _, _, _ => by simp
  | _, _, .cons (cs := cs) hs hprin hconns hrest, _, hy => by
      rw [hs] at hy
      cases hy
      have h1 := nSh_le_of_TL hprin (sub_child hs 0)
      have h2 := nSh_le_of_TLC hconns (sub_child hs 1)
      have h3 := nSh_le_of_TLG hrest (sub_child hs 2)
      rw [sum_ofFn_map] at h2
      simp only [List.map_cons, List.sum_cons, nSh, AT.gens]
      omega
theorem nSh_le_of_TLC {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {l : List (CEx L)}, TLC t cut Cls p l → ∀ {y : AT}, sub t p = some y →
      (l.map (nSh cut)).sum ≤ y.gens
  | _, _, .nil _, _, _ => by simp
  | _, _, .cons hs h hrest, _, hy => by
      rw [hs] at hy
      cases hy
      have h1 := nSh_le_of_TL h (sub_child hs 0)
      have h2 := nSh_le_of_TLC hrest (sub_child hs 1)
      simp only [List.map_cons, List.sum_cons, AT.gens]
      omega
end

end Count

/-! ## 4. The exposed nodes of a term of the corrected cut, from TREE-LINK -/

section Nodes
variable {F : RuleFam} {γ θ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
  {t : ShellIx (St F γ ω L j).aIdx}

/-- **A term of the corrected cut has at most `gens + 1` exposed nodes** (the root shell and one
per `gcons` position of the root's actual tree), given TREE-LINK at the shell. -/
theorem nodes_le_of_TL
    (h : TL (QPBXY.rootT F γ L ω j i) (cutYG F γ θ L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
      ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ ∈ ltYCx F γ (cutYG F γ θ) L ω j i t,
      (shellRows plusAt val (toL τ)).length ≤ (QPBXY.rootT F γ L ω j i).gens + 1 := by
  intro τ hτ
  rw [length_shellRows_labelingsC plusAt val _ _ τ hτ]
  have h0 := nSh_le_of_TL h (y := QPBXY.rootT F γ L ω j i) rfl
  unfold texShellAtC rootC
  simp only [nSh, Finset.sum_const_zero, add_zero]
  omega

/-- **The copies of a term of the corrected cut number at most `3 (gens + 1)`.** -/
theorem copies_len_le_of_TL
    (h : TL (QPBXY.rootT F γ L ω j i) (cutYG F γ θ L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
      ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → Bool)
    (τ : CLEx L) (hτ : τ ∈ ltYCx F γ (cutYG F γ θ) L ω j i t) :
    (copiesOf plusAt val keep (toL τ)).length ≤ 3 * ((QPBXY.rootT F γ L ω j i).gens + 1) := by
  unfold copiesOf
  rw [length_nodeCopies]
  refine (sum_length_le_three _ (rows_le_three F γ ω L _ j i t plusAt val τ hτ)).trans ?_
  exact Nat.mul_le_mul_left 3 (nodes_le_of_TL h plusAt val τ hτ)

end Nodes

/-! ## 5. The budget rows of DR-SEL, from TREE-LINK and a Y certificate -/

/-- `C_E(k_T, V_T) = 34138.48 ≤ C_E − 124`: the effective slack of the erased-grade row. -/
theorem CE_VcT_slack : QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ QPConstEx.CET2 - 124 := by
  norm_num [QUY2Erase.CE, QPBXY.kT, QUY2Count.VcT, QPConstEx.CET2]

/-- `C_E` and `V` of `cBX q` do not depend on `q` (no condition on `qStar`). -/
theorem cBX_CE_V (q : QXFinal3.Par) :
    (QXFinal3.cBX q).CE = QPConstEx.CET2 ∧ (QXFinal3.cBX q).V = QPConstEx.VT2 := ⟨rfl, rfl⟩

section Budget
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The budget rows of DR-SEL at `F3`**: under TREE-LINK at the shell, a selection whose copies
carry a Y certificate (`QUY2Erase.YCert`, CP2-B §§4–9) has `Σ ers ≤ C_E n` and `#ers ≤ V n`,
`C_E = 34263`, `V = 317/266` (through `#copies ≤ V_T n`, `V_T = 3/22 + 51/266`). -/
theorem budget_of_ycert (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)
      (cutYG (QXFinal3.F3 P q) γ (2 / 3) L ω j i t) (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i)
      [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) L ω j i t)
    (keep : SInfo L → Bool)
    (Y : QUY2Erase.YCert (copiesOf (plusRun (QXFinal3.F3 P q) γ ω L)
      (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ))
      (grade (QXFinal3.F3 P q) γ ω L j i) QPBXY.kT) :
    (((ersOfC (QXFinal3.F3 P q) γ L ω keep τ).sum : ℕ) : ℝ) ≤
        (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i ∧
      ((ersOfC (QXFinal3.F3 P q) γ L ω keep τ).length : ℝ) ≤
        (QXFinal3.cBX q).V * grade (QXFinal3.F3 P q) γ ω L j i := by
  set n : ℕ := grade (QXFinal3.F3 P q) γ ω L j i
  set cs := copiesOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep
    (toL τ)
  have he : ersOfC (QXFinal3.F3 P q) γ L ω keep τ = erasedN cs :=
    erasedOf_eq (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)
  have hlen := copies_len_le_of_TL hTL (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep τ hτ
  have hV : (cs.length : ℝ) ≤ QUY2Count.VcT * n := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [he, (cBX_CE_V q).1, (cBX_CE_V q).2]
  refine ⟨?_, ?_⟩
  · have h1 := QUY2Erase.erased_sum_le Y hV
    have h2 : QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ QPConstEx.CET2 :=
      (QUY2Iface.CE_mono QPBXY.kT QUY2Count.VcT_le_VT2).trans QPBXY.CE_kT_le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hn)
  · have h1 : ((erasedN cs).length : ℝ) ≤ cs.length := by exact_mod_cast length_erasedN_le cs
    exact h1.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

theorem length_keptRowsOf_le {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → Bool) (τ : LEx L) :
    (keptRowsOf plusAt val (fun σ _ => keep σ) τ).length ≤ (copiesOf plusAt val keep τ).length := by
  unfold keptRowsOf copiesOf
  rw [length_nodeCopies]
  generalize shellRows plusAt val τ = l
  induction l with
  | nil => simp
  | cons p l ih =>
      beta_reduce at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := List.length_filter_le (fun _ => keep p.1) p.2
      omega

/-- **DR's row clause is free**: under TREE-LINK the record of any selection has at most `V n` rows
(`V = 317/266`, T2B's `V` at `T3`), through REC-CC and `#copies ≤ V_T n`. -/
theorem recRows_le (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)
      (cutYG (QXFinal3.F3 P q) γ (2 / 3) L ω j i t) (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i)
      [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) :
    ((toClass (QPBX.recSt (QXFinal3.F3 P q) γ L ω j i
        (codeOfC (QXFinal3.F3 P q) γ L ω j i pv keep τ))).rows.length : ℝ) ≤
      (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).V * grade (QXFinal3.F3 P q) γ ω L j i := by
  have hp := hRecRowsCC (QXFinal3.F3 P q) γ L ω j i t (cutYG (QXFinal3.F3 P q) γ (2 / 3) L ω j i t)
    (fun σ _ => keep σ) (QPBXY.pivOf (QXFinal3.F3 P q) γ L ω j i pv) τ hτ
  have h1 : (toClass (QPBX.recSt (QXFinal3.F3 P q) γ L ω j i
      (codeOfC (QXFinal3.F3 P q) γ L ω j i pv keep τ))).rows.length =
      (keptRowsOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
        (fun σ _ => keep σ) (toL τ)).length := hp.length_eq
  have h2 := length_keptRowsOf_le (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)
  have hlen := copies_len_le_of_TL hTL (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep τ hτ
  have hV := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  have hKV : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).V = QPConstEx.VT2 := rfl
  rw [h1, hKV]
  have h3 : ((keptRowsOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
      (fun σ _ => keep σ) (toL τ)).length : ℝ) ≤
      (copiesOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep
        (toL τ)).length := by exact_mod_cast h2
  exact h3.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

end Budget

/-! ## 6. The frozen pieces and the assembly -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)

/-- **SEL-CERT (frozen; Y + DR)**: per capped shell pivots `pv`; per surviving term a node selection
whose copies carry a Y certificate (CP2-B §§4–9: every erased copy in one of the seven deletion
sets with the paper's caps) and whose record has DR's certificate. This is `DRSelStmtCx` with the
budget rows replaced by their source (`budget_of_ycert`). -/
def SelCertStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          QPDR.KeptRowsDR T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- An interface predicate between Y's selection and DR's certificate (per shell, term, selection):
what DR may assume about the kept rows (CP2-B §9's list of Y conclusions). -/
abbrev AdmFam : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → (SInfo L → Bool) → Prop

variable (Adm : AdmFam F γ)

/-- **Y-DEL (the Y half, along `Adm`)**: per surviving term a selection with a Y certificate of its
copies that meets the interface `Adm`. -/
def YDelStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧ Adm L ω j i t τ keep

end Frozen

section Assembly
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **DR-SEL at the corrected cut from TREE-LINK and SEL-CERT** (budget rows proved). -/
theorem drSel_of_pieces {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3))
    (hS : SelCertStmt (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      QPBXY.kT) :
    DRSelStmtCx (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      (QXFinal3.cBX q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := budget_of_ycert hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

end Assembly

/-- **DR-SEL (C8), headline**: the statement of `RemainingNowG.dr_sel` at `γ`, from TREE-LINK at the
corrected cut (C5, `TreeLinkStmtCG`) and SEL-CERT (Y's certificate of the erased copies and DR's
certificate of the kept rows). -/
theorem drSel_F3G (P : DisorderLaw) (γ : ℝ) (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    (hS : SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ (cutYG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) QPBXY.kT) :
    DRSelStmtCx (QXFinal3.F3 P QUConst.qStar) γ (cutYG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) (QXFinal3.cBX QUConst.qStar) :=
  drSel_of_pieces hγ hTL hS

/-- **The field `RemainingNowG.dr_sel`** from TREE-LINK and SEL-CERT on the range. -/
theorem dr_sel_field (P : DisorderLaw)
    (hTL : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      TreeLinkStmtCG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    (hS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ (cutYG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
        (QXFinal3.T3 P QUConst.qStar) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      DRSelStmtCx (QXFinal3.F3 P QUConst.qStar) γ (cutYG (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
        (QXFinal3.T3 P QUConst.qStar) (QXFinal3.cBX QUConst.qStar) :=
  fun γ hγ => drSel_F3G P γ hγ (hTL γ hγ) (hS γ hγ)

/-! ## 7. Sanity: the Y half alone is trivial at keep-all -/

section Sanity
open QUY2Erase

/-- An empty deletion set has a ply certificate. -/
def plyEmpty {ι : Type} (S : Finset ι) (c : ι → ℕ) (P0 : ℕ) (B n : ℝ) (hS : S = ∅)
    (hB : 0 ≤ B * n) : PlyCert S c P0 B n where
  α := Unit
  A := ∅
  anc := fun _ => ()
  X := fun _ => 0
  mem := by intro i hi; simp [hS] at hi
  cap := by intro i hi; simp [hS] at hi
  X_nonneg := by intro a ha; simp at ha
  ply := by intro a ha; simp at ha
  budget := by simpa using hB

theorem erIdx_eq_empty {cs : List Copy} (h : ∀ c ∈ cs, c.kept = true) : erIdx cs = ∅ := by
  ext x
  simp only [erIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rw [h _ (List.get_mem cs x)]
  simp

theorem delSet_eq_empty {cs : List Copy} (h : ∀ c ∈ cs, c.kept = true)
    (del : Fin cs.length → Del) (d : Del) : delSet cs del d = ∅ := by
  unfold delSet
  rw [erIdx_eq_empty h]
  rfl

/-- **A copy list with no erased copy has a Y certificate** (at `k_T`). -/
theorem ycert_allKept (cs : List Copy) (h : ∀ c ∈ cs, c.kept = true) (n : ℕ) :
    Nonempty (YCert cs n QPBXY.kT) := by
  have hD := delSet_eq_empty h (fun _ => Del.outer)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨{
    del := fun _ => Del.outer,
    nh_pos := ?_,
    outer_card := ?_,
    outer_cost := ?_,
    small_cost := ?_,
    zspan := plyEmpty _ _ _ _ _ (hD _) (mul_nonneg (by norm_num [QPBXY.kT]) hn),
    preb := plyEmpty _ _ _ _ _ (hD _) (mul_nonneg (by norm_num [QPBXY.kT]) hn),
    thin := plyEmpty _ _ _ _ _ (hD _) (mul_nonneg (by norm_num [QPBXY.kT]) hn),
    pstar := plyEmpty _ _ _ _ _ (hD _) (mul_nonneg (by norm_num [QPBXY.kT]) hn),
    short := ?_ }⟩
  · intro x hx; rw [erIdx_eq_empty h] at hx; simp at hx
  · rw [hD]; simp
  · intro x hx; rw [hD] at hx; simp at hx
  · intro x hx; rw [hD] at hx; simp at hx
  · rw [hD, Finset.sum_empty]
    exact mul_nonneg (by norm_num [QPBXY.kT]) hn

theorem kept_copiesOf_true {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : LEx L) :
    ∀ c ∈ copiesOf plusAt val (fun _ => true) τ, c.kept = true := by
  intro c hc
  simp only [copiesOf, nodeCopies, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨p, -, h, -, rfl⟩ := hc
  rfl

/-- The keep-all interface. -/
def keepAllAdm (F : RuleFam) (γ : ℝ) : AdmFam F γ := fun _ _ _ _ _ _ keep => keep = fun _ => true

/-- **Sanity: Y-DEL holds at keep-all** (no erased copy needs a deletion set). So SEL-CERT's Y
clause can always be met; at keep-all the whole content is DR's certificate of every row (which
the paper does not claim: the outer root copies and the small rows are erased in CP2-B §§1, 4). -/
theorem yDel_keepAll (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) :
    YDelStmt F γ cut QPBXY.kT (keepAllAdm F γ) := by
  intro L ω j i t _ τ _ _
  exact ⟨fun _ => true, ycert_allKept _ (kept_copiesOf_true _ _ _) _, rfl⟩

end Sanity

end QPBXTCSel

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

set_option linter.unusedSectionVars false in
theorem QPBXTCSel.cBX_CE_Vg (q : QXFinal3.Par) :
    (QXFinal3.cBXg Crec q).CE = Crec.CE ∧ (QXFinal3.cBXg Crec q).V = QPConstEx.VT2 := ⟨rfl, rfl⟩

end

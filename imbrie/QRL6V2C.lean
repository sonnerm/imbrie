import imbrie.QRL6G
import imbrie.QRL6A
import imbrie.QRL6D
import imbrie.QRL6V2H
import imbrie.QRL6E
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPBXTCLinkF3
import imbrie.QRYCDist
import imbrie.QRCI
import imbrie.QRL6
import imbrie.QRL6V2
import imbrie.QRL6F
import imbrie.QUY1Tree

/-! # QRL6V2C · L6c v2, window-only form: statement, glue to `HallCapR`, and the projected core

Round of 2026-12-09, item M9 L6c v2 (`QR_L6V2_log.md` §1b). Log: `QR_L6V2C_log.md`. New file; no existing
file edited.

**Statements.**
* `AntiChain2W F γ cut Z`: the antichain `AntiChain2Z` with the WINDOW-ONLY projected hull `QRL6E.ProjHullW`
  (two sites of one window of the node) in place of `ProjHull` (footprint `FootN = wins ∪ ctx`).
* `L6cStmtW Crec P γ`: `AntiChain2W` at the consumer's family, cut and oracle `zsQ₀` (`¬ zsStop₀`).

**Glue (proved).** `clockPlyW_of_cdW : AntiChain2W … Z → ChainClockR … → QRL6E.ClockPlyW P γ Z` (the counting of
`QRL6V2CP.clockPlyZ_of_cdZ`), then `hallCapR_v2_of_W`: `HallCapR` at every `zs ⊇ zsStop₀`, every `ps`, for
`cQneed ≤ K_A ≤ KmaxL6`, `p' > 1`, from `L6cStmtW` alone (L6a, L6b v2, L6d are the proved `QRL6A.l6a`,
`QRL6V2H.l6bStmtV2`, `QRL6D.l6d`).

**The projected core (proved).** `core3`: three nodes with cell sets `N_k` that are intervals, an own
non-repeated cell `n_k ∈ N_k` not in the others' sets, and projected hulls through `u` whose ends lie between
cells of `N_k`: impossible.

**Reduction (proved).** `antiChain2W_of_cellIv : CellIvStmt F γ → AntiChain2W F γ cut (zsStop₀ F γ θ)` for
`θ ≤ 1`. `CellIvStmt` is the tree-side bridge (B2/B3 of §1b) at every shell occurrence `q` of `rootE`: the root
cells of the leaves below the principal `q ++ [0]` and the connectors `q ++ [1]` of `rootT` form an interval of
cells, and every window site of the node has its root cell between two of them. Positions (B1) need nothing
beyond `QRL6G.tagPF_shO`; disjointness is `NodeIn`-incomparability of the positions; positivity is `¬ Dense` at
`q ++ [0]` (`¬ zsStop₀`). `Covered` and `OneCell` are not used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRL6V2C

open PX.FH CLEx QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink QRYCDist QRCI QRL6 QRL6V2
  QRL6F QRL6E

/-! ## 1. The window-only statement -/

section Pieces
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (Z : ZsO F γ)

/-- **L6c, window-only, generic in `Z`**: `AntiChain2Z` with the window-only projected hull `ProjHullW`. -/
def AntiChain2W : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (u : ℕ) (e₁ e₂ e₃ : List ℕ × SInfo L × KRow),
          e₁ ∈ tagPF F γ ω τ → e₂ ∈ tagPF F γ ω τ → e₃ ∈ tagPF F γ ω τ →
          e₁.1 ≠ e₂.1 → e₁.1 ≠ e₃.1 → e₂.1 ≠ e₃.1 →
          (∀ e ∈ [e₁, e₂, e₃], rootInfo τ ≠ some e.2.1 ∧ ¬ Z L ω j i t τ e.2.1 ∧
            ProjHullW (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) →
          NodeIn e₁.1 e₂.1 ∨ NodeIn e₂.1 e₁.1 ∨ NodeIn e₁.1 e₃.1 ∨ NodeIn e₃.1 e₁.1 ∨
            NodeIn e₂.1 e₃.1 ∨ NodeIn e₃.1 e₂.1

variable {F γ cut}

end Pieces

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **L6c v2, window-only** (`¬ zsStop₀`, `ProjHullW`). -/
def L6cStmtW (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → AntiChain2W (F3q Crec P) γ (cutQ Crec P γ) (zsQ₀ Crec P γ)

variable {Crec}

/-! ## 2. `ClockPlyW` from the window-only antichain and L6d -/

/-- **`ClockPlyW Z` from `AntiChain2W Z` and `ChainClockR`** (the counting of `QRL6V2CP.clockPlyZ_of_cdZ`). -/
theorem clockPlyW_of_cdW {P : DisorderLaw} {γ : ℝ} {Z : ZsO (F3q Crec P) γ}
    (hC : AntiChain2W (F3q Crec P) γ (cutQ Crec P γ) Z)
    (hD : ChainClockR (F3q Crec P) γ (cutQ Crec P γ)) : ClockPlyW (Crec := Crec) P γ Z := by
  intro L ω j i t hf τ hτ hne u c
  have hc := hC L ω j i t hf τ hτ hne
  have hd := hD L ω j i t hf τ hτ hne
  have hmap : (tagPF (F3q Crec P) γ ω τ).map Prod.snd = tagF (F := F3q Crec P) (γ := γ) ω τ :=
    pfTagP_map_snd _ _ τ []
  have h0 := pfCard_fin (tagF (F := F3q Crec P) (γ := γ) ω τ)
    (fun x => rootInfo τ ≠ some x.1 ∧ ¬ Z L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i) x.1 u)
  suffices h : List.countP (fun x => @decide (rootInfo τ ≠ some x.1 ∧
      ¬ Z L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i) x.1 u)
        (Classical.propDecidable _)) (tagF (F := F3q Crec P) (γ := γ) ω τ) ≤ 6 by
    convert h0.trans_le h
  rw [← hmap, List.countP_map]
  refine pfCount_le (tagPF (F3q Crec P) γ ω τ) (fun e => e.1)
    (fun e => rootInfo τ ≠ some e.2.1 ∧ ¬ Z L ω j i t τ e.2.1 ∧ e.2.2.t = c ∧
      ProjHullW (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        e.2.1 u) ?_ ?_
  · intro q
    convert pfTagP_cnt _ _ τ [] hd.1 q
  · intro e₁ h₁ e₂ h₂ e₃ h₃ r₁ r₂ r₃ n12 n13 n23
    have hcl : ∀ e ∈ tagPF (F3q Crec P) γ ω τ, e.2.2.t = e.2.1.clock := pfTagP_clock _ _ τ []
    have k1 := hcl _ h₁
    have k2 := hcl _ h₂
    have k3 := hcl _ h₃
    have := hc u e₁ e₂ e₃ h₁ h₂ h₃ n12 n13 n23 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨r₁.1, r₁.2.1, r₁.2.2.2⟩
      · exact ⟨r₂.1, r₂.2.1, r₂.2.2.2⟩
      · exact ⟨r₃.1, r₃.2.1, r₃.2.2.2⟩)
    have c1 := r₁.2.2.1
    have c2 := r₂.2.2.1
    have c3 := r₃.2.2.1
    rcases this with h | h | h | h | h | h
    · have := hd.2 _ h₁ _ h₂ h; omega
    · have := hd.2 _ h₂ _ h₁ h; omega
    · have := hd.2 _ h₁ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₁ h; omega
    · have := hd.2 _ h₂ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₂ h; omega

/-! ## 3. `HallCapR` v2 from the window-only L6c -/

/-- **`HallPlyR 12960` at every `zs ⊇ zsStop₀`** from the window-only L6c (L6a, L6b v2, L6d proved). -/
theorem hallPly_v2_of_W {P : DisorderLaw} {γ KA p' : ℝ} (hW : L6cStmtW Crec P γ)
    (hγ : (F3q Crec P).InRange γ) (hK : QPDRP9.cQneed (F3q Crec P) ≤ KA) (hKm : KA ≤ KmaxL6)
    (hp : 1 < p') {zs ps : ZsO (F3q Crec P) γ} (hz : QRM7.ZsLe (zsQ₀ Crec P γ) zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallPlyR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 12960 :=
  l6e_of (zsQ₀ Crec P γ) (clockPlyW_of_cdW (hW hγ) (QRL6D.l6d P γ hγ)) hγ
    (QRL6A.l6a P γ KA p' hγ zs ps) (QRL6V2H.l6bStmtV2 P γ KA p' hγ hK hKm hp zs ps) hz hBud

/-- **`HallCapR` v2 from the window-only L6c** (`D' = 38880`, `2D' = G_H`). -/
theorem hallCapR_v2_of_W {P : DisorderLaw} {γ KA p' : ℝ} (hW : L6cStmtW Crec P γ)
    (hγ : (F3q Crec P).InRange γ) (hK : QPDRP9.cQneed (F3q Crec P) ≤ KA) (hKm : KA ≤ KmaxL6)
    (hp : 1 < p') {zs ps : ZsO (F3q Crec P) γ} (hz : QRM7.ZsLe (zsQ₀ Crec P γ) zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallCapR (F3q Crec P) γ (cutQ Crec P γ) (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) (prPaper KA p')
      zs ps :=
  hallCapR_of_ply (D' := 38880) (by norm_num) (by norm_num) (by rw [GH_F3q])
    (hallPly_v2_of_W hW hγ hK hKm hp hz hBud)

end F3g

/-! ## 4. The projected core (pure) -/

section Core

/-- Off the repeated cells the projection steps by one. -/
theorem projC_succ (O : Finset ℕ) {c : ℕ} (hc : c ∉ O) : QRM7.projC O (c + 1) = QRM7.projC O c + 1 := by
  unfold QRM7.projC
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [hc, not_false_eq_true, ite_true]
  exact Finset.card_insert_of_notMem (by simp)

/-- A set of cells closed under betweenness. -/
def IsIv (N : ℕ → Prop) : Prop := ∀ c₁ c₂ c, N c₁ → N c₂ → c₁ ≤ c → c ≤ c₂ → N c

/-- **One projected node**: its cell set `N` is an interval, the projected hull `[π lo, π hi]` (cells `lo`,
`hi`) contains `u`, `lo` and `hi` lie between cells of `N`, and `n ∈ N` is an own non-repeated cell. -/
structure PNode (O : Finset ℕ) (u : ℕ) (N : ℕ → Prop) (lo hi n : ℕ) : Prop where
  iv : IsIv N
  cLo : ∃ c, N c ∧ c ≤ lo
  cHi : ∃ c, N c ∧ hi ≤ c
  ulo : QRM7.projC O lo ≤ u
  uhi : u ≤ QRM7.projC O hi
  mem : N n
  nrep : n ∉ O

/-- **Three nodes in a row**: own cells `n₁ < n₂ < n₃`, `n₂` outside the sets of the other two: the hulls of
nodes `1` and `3` cannot both contain `u`. -/
theorem core_row {O : Finset ℕ} {u : ℕ} {N₁ N₂ N₃ : ℕ → Prop} {l₁ h₁ n₁ l₂ h₂ n₂ l₃ h₃ n₃ : ℕ}
    (a₁ : PNode O u N₁ l₁ h₁ n₁) (a₂ : PNode O u N₂ l₂ h₂ n₂) (a₃ : PNode O u N₃ l₃ h₃ n₃)
    (h12 : n₁ < n₂) (h23 : n₂ < n₃) (x1 : ¬ N₁ n₂) (x3 : ¬ N₃ n₂) : False := by
  obtain ⟨c, hc, hhc⟩ := a₁.cHi
  have hc2 : c < n₂ := by
    by_contra hh
    exact x1 (a₁.iv n₁ c n₂ a₁.mem hc h12.le (by omega))
  obtain ⟨c', hc', hlc⟩ := a₃.cLo
  have hc3 : n₂ < c' := by
    by_contra hh
    exact x3 (a₃.iv c' n₃ n₂ hc' a₃.mem (by omega) h23.le)
  have e1 : QRM7.projC O h₁ ≤ QRM7.projC O n₂ := QRM7.projC_mono O (by omega)
  have e2 : QRM7.projC O (n₂ + 1) ≤ QRM7.projC O l₃ := QRM7.projC_mono O (by omega)
  rw [projC_succ O a₂.nrep] at e2
  have := a₁.uhi
  have := a₃.ulo
  omega

/-- **The projected core**: three projected nodes through one point `u`, each with an own non-repeated cell
outside the cell sets of the other two, cannot exist. -/
theorem core3 {O : Finset ℕ} {u : ℕ} {N₁ N₂ N₃ : ℕ → Prop} {l₁ h₁ n₁ l₂ h₂ n₂ l₃ h₃ n₃ : ℕ}
    (a₁ : PNode O u N₁ l₁ h₁ n₁) (a₂ : PNode O u N₂ l₂ h₂ n₂) (a₃ : PNode O u N₃ l₃ h₃ n₃)
    (x12 : ¬ N₁ n₂) (x13 : ¬ N₁ n₃) (x21 : ¬ N₂ n₁) (x23 : ¬ N₂ n₃) (x31 : ¬ N₃ n₁)
    (x32 : ¬ N₃ n₂) : False := by
  have d12 : n₁ ≠ n₂ := fun h => x21 (h ▸ a₂.mem)
  have d13 : n₁ ≠ n₃ := fun h => x31 (h ▸ a₃.mem)
  have d23 : n₂ ≠ n₃ := fun h => x32 (h ▸ a₃.mem)
  rcases lt_or_gt_of_ne d12 with h12 | h12 <;> rcases lt_or_gt_of_ne d13 with h13 | h13 <;>
    rcases lt_or_gt_of_ne d23 with h23 | h23
  · exact core_row a₁ a₂ a₃ h12 h23 x12 x32
  · exact core_row a₁ a₃ a₂ h13 h23 x13 x23
  · omega
  · exact core_row a₃ a₁ a₂ h13 h12 x31 x21
  · exact core_row a₂ a₁ a₃ h12 h13 x21 x31
  · omega
  · exact core_row a₂ a₃ a₁ h23 h13 x23 x13
  · exact core_row a₃ a₂ a₁ h23 h12 x32 x12

end Core

/-! ## 5. The tree side: node cells, disjointness, positivity -/

section Tree
open QUY1Tree

/-- The leaves of the principal (`q ++ [0]`) and the connectors (`q ++ [1]`) of the node at `q`. -/
def nodeLv (t : QUBxTree.AT) (q : List ℕ) : Finset (List ℕ) := below t (q ++ [0]) ∪ below t (q ++ [1])

/-- The root cells of those leaves. -/
def nodeCells (t : QUBxTree.AT) (ρ : ℕ → ℕ) (q : List ℕ) : Finset ℕ :=
  (nodeLv t q).biUnion (leafCells t ρ)

/-- **The cell-interval property of a node** (bridges B2/B3 of `QR_L6V2_log.md` §1b, window-only): the root
cells of the leaves of its principal and connectors form an interval of cells, and every window site of its
tag has its root cell between two of them. -/
def CellIv {L : ℕ} (t : QUBxTree.AT) (ρ : ℕ → ℕ) (q : List ℕ) (σ : SInfo L) : Prop :=
  (below t (q ++ [0])).Nonempty → IsIv (· ∈ nodeCells t ρ q) ∧
    ∀ I ∈ σ.wins, ∀ x : ℤ, InIv I x →
      (∃ c ∈ nodeCells t ρ q, c ≤ ρ x.toNat) ∧ ∃ c ∈ nodeCells t ρ q, ρ x.toNat ≤ c

/-- **`CellIvStmt`**: the cell-interval property at every shell occurrence of the root expression, at every
capped shell. -/
def CellIvStmt (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (q : List ℕ) (σ : SInfo L), ShO (rootE F γ L ω j i) [] q σ →
        CellIv (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)) q σ

/-- **Witness**: `CellIv` holds for every node when all sites lie in one root cell and the tag has no
windows (so the hypothesis is satisfiable node by node). -/
theorem cellIv_witness {L : ℕ} (σ : SInfo L) (hσ : σ.wins = []) (t : QUBxTree.AT) (q : List ℕ) :
    CellIv t (fun _ => 0) q σ := by
  intro _
  refine ⟨?_, fun I hI => by simp [hσ] at hI⟩
  intro c₁ c₂ c h1 h2 hc1 hc2
  have hsub : ∀ c' ∈ nodeCells t (fun _ => 0) q, c' = 0 := by
    intro c' hc'
    simp only [nodeCells, Finset.mem_biUnion, leafCells, Finset.mem_image] at hc'
    obtain ⟨_, -, _, -, rfl⟩ := hc'
    rfl
  have e1 := hsub _ h1
  have e2 := hsub _ h2
  have : c = c₁ := by omega
  rw [this]; exact h1

/-- Leaves of `NodeIn`-incomparable distinct positions are disjoint. -/
theorem nodeLv_disj (t : QUBxTree.AT) {q q' : List ℕ} (hne : q ≠ q') (h1 : ¬ NodeIn q q')
    (h2 : ¬ NodeIn q' q) {l : List ℕ} (hl : l ∈ nodeLv t q) (hl' : l ∈ nodeLv t q') : False := by
  have key : ∀ {q q' : List ℕ} {b b' : ℕ}, b ≤ 1 → q ≠ q' → ¬ NodeIn q q' →
      ¬ q ++ [b] <+: q' ++ [b'] := by
    intro q q' b b' hb hne hn hpre
    obtain ⟨r, hr⟩ := hpre
    rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
    · simp only [List.append_nil] at hr
      exact hne (List.append_inj_left' hr rfl)
    · have e : q ++ [b] ++ r'.concat c = (q ++ b :: r') ++ [c] := by simp
      rw [e] at hr
      have := (List.append_inj' hr rfl).1
      exact hn ⟨b, r', hb, this.symm⟩
  have mem : ∀ {q : List ℕ} {l : List ℕ}, l ∈ nodeLv t q → ∃ b ≤ 1, q ++ [b] <+: l := by
    intro q l hl
    simp only [nodeLv, Finset.mem_union, below, Finset.mem_filter] at hl
    rcases hl with h | h
    · exact ⟨0, by norm_num, h.2⟩
    · exact ⟨1, le_rfl, h.2⟩
  obtain ⟨b, hb, hp⟩ := mem hl
  obtain ⟨b', hb', hp'⟩ := mem hl'
  rcases List.prefix_or_prefix_of_prefix hp hp' with h | h
  · exact key hb hne h1 h
  · exact key hb' (Ne.symm hne) h2 h

/-- **Positivity**: a node that is not `θ`-dense (`θ ≤ 1`) has a non-repeated cell. -/
theorem nrep_of_not_dense {ι : Type} [DecidableEq ι] {LP G : Finset ι} {cl : ι → Finset ℕ}
    {ml : ι → ℕ} {θ : ℝ} (hθ : θ ≤ 1) (h : ¬ QUY1Frontier.Dense LP cl ml θ G) :
    ∃ n ∈ G.biUnion cl, n ∉ QUY1Frontier.rep LP cl := by
  by_contra hn
  push Not at hn
  apply h
  have h0 : QUY1Frontier.plen LP cl G = 0 := by
    unfold QUY1Frontier.plen
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact fun n hn' => hn n hn'
  unfold QUY1Frontier.Dense
  rw [h0]
  have : (0 : ℝ) ≤ ((∑ l ∈ G, ml l : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at this ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hθ) this]

/-- A non-repeated cell lies in at most one leaf. -/
theorem nrep_unique {ι : Type} [DecidableEq ι] {LP : Finset ι} {cl : ι → Finset ℕ} {n : ℕ}
    (hn : n ∉ QUY1Frontier.rep LP cl) {l l' : ι} (hl : l ∈ LP) (hl' : l' ∈ LP) (h : n ∈ cl l)
    (h' : n ∈ cl l') : l = l' := by
  by_contra hne
  apply hn
  unfold QUY1Frontier.rep
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨l, hl, h⟩, ?_⟩
  have : ({l, l'} : Finset ι) ⊆ LP.filter fun x => n ∈ cl x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hl, h⟩
    · exact Finset.mem_filter.2 ⟨hl', h'⟩
  have := Finset.card_le_card this
  rw [Finset.card_pair hne] at this
  omega

end Tree

/-! ## 6. The reduction `CellIvStmt → AntiChain2W` at `zsStop₀` -/

section Red
open QUY1Tree
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

/-- The data of one qualifying entry: its position `[0,0] ++ q`, its projected node, its own cell. -/
theorem entry_node {θ : ℝ} (hθ : θ ≤ 1) (hCI : CellIvStmt F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) {u : ℕ} {e : List ℕ × SInfo L × KRow}
    (he : e ∈ tagPF F γ ω τ) (hr : rootInfo τ ≠ some e.2.1) (hz : ¬ zsStop₀ F γ θ L ω j i t τ e.2.1)
    (hW : ProjHullW (rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) :
    ∃ q, e.1 = [0, 0] ++ q ∧ ∃ lo hi n, n ∈ (below (QPBXY.rootT F γ L ω j i) (q ++ [0])).biUnion
        (leafCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j))) ∧
      PNode (QRM7.repF F γ L ω j i) u
        (· ∈ nodeCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)) q) lo hi n := by
  obtain ⟨q, hq, hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have hns : ¬ QPBXY.StopAt F γ θ L ω j i (q ++ [0]) := fun hs => hz ⟨q, hsh, hs⟩
  have hnd := fun hd => hns (Or.inr (Or.inr hd))
  obtain ⟨n, hn, hnr⟩ := nrep_of_not_dense hθ hnd
  have hbne : (below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty := by
    obtain ⟨l, hl, -⟩ := Finset.mem_biUnion.1 hn
    exact ⟨l, hl⟩
  obtain ⟨hiv, hwin⟩ := hCI L ω j i t hf q e.2.1 hsh hbne
  obtain ⟨I, hI, x₁, x₂, hx₁, hx₂, hu₁, hu₂⟩ := hW
  obtain ⟨⟨c₁, hc₁, hc₁'⟩, -⟩ := hwin I hI x₁ hx₁
  obtain ⟨-, ⟨c₂, hc₂, hc₂'⟩⟩ := hwin I hI x₂ hx₂
  have hnm : n ∈ nodeCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)) q := by
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_union_left _ hl, hl'⟩
  exact ⟨q, hq, _, _, n, hn, ⟨hiv, ⟨c₁, hc₁, hc₁'⟩, ⟨c₂, hc₂, hc₂'⟩, hu₁, hu₂, hnm, hnr⟩⟩

/-- Two entries at `NodeIn`-incomparable distinct positions: the own cell of one is outside the other's
node cells. -/
theorem own_out {t : QUBxTree.AT} {ρ : ℕ → ℕ} {q q' : List ℕ} (hne : q ≠ q') (h1 : ¬ NodeIn q q')
    (h2 : ¬ NodeIn q' q) {n : ℕ} (hn : n ∈ (below t (q' ++ [0])).biUnion (leafCells t ρ))
    (hnr : n ∉ QUY1Frontier.rep (lpos t) (leafCells t ρ)) : n ∉ nodeCells t ρ q := by
  intro hm
  obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hm
  obtain ⟨l₀, hl₀, hl₀'⟩ := Finset.mem_biUnion.1 hn
  have hlp : l ∈ lpos t := by
    simp only [nodeLv, Finset.mem_union] at hl
    rcases hl with h | h <;> exact below_sub t _ h
  have e := nrep_unique hnr hlp (below_sub t _ hl₀) hl' hl₀'
  subst e
  exact nodeLv_disj t hne h1 h2 hl (Finset.mem_union_left _ hl₀)

theorem nodeIn_lift {q q' : List ℕ} (h : NodeIn q q') : NodeIn ([0, 0] ++ q) ([0, 0] ++ q') := by
  obtain ⟨b, r, hb, rfl⟩ := h
  exact ⟨b, r, hb, by simp⟩

/-- **L6c v2, window-only, from the cell-interval property** (every `θ ≤ 1`). -/
theorem antiChain2W_of_cellIv {θ : ℝ} (hθ : θ ≤ 1) (hCI : CellIvStmt F γ) :
    AntiChain2W F γ cut (zsStop₀ F γ θ) := by
  intro L ω j i t hf τ hτ hne u e₁ e₂ e₃ h₁ h₂ h₃ d₁₂ d₁₃ d₂₃ hq
  have g₁ := hq e₁ (by simp)
  have g₂ := hq e₂ (by simp)
  have g₃ := hq e₃ (by simp)
  obtain ⟨q₁, p₁, l₁, k₁, n₁, m₁, a₁⟩ := entry_node hθ hCI hf hτ h₁ g₁.1 g₁.2.1 g₁.2.2
  obtain ⟨q₂, p₂, l₂, k₂, n₂, m₂, a₂⟩ := entry_node hθ hCI hf hτ h₂ g₂.1 g₂.2.1 g₂.2.2
  obtain ⟨q₃, p₃, l₃, k₃, n₃, m₃, a₃⟩ := entry_node hθ hCI hf hτ h₃ g₃.1 g₃.2.1 g₃.2.2
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨i12, i21, i13, i31, i23, i32⟩ := hno
  rw [p₁, p₂] at i12 i21
  rw [p₁, p₃] at i13 i31
  rw [p₂, p₃] at i23 i32
  have q12 : q₁ ≠ q₂ := fun h => d₁₂ (by rw [p₁, p₂, h])
  have q13 : q₁ ≠ q₃ := fun h => d₁₃ (by rw [p₁, p₃, h])
  have q23 : q₂ ≠ q₃ := fun h => d₂₃ (by rw [p₂, p₃, h])
  have j12 : ¬ NodeIn q₁ q₂ := fun h => i12 (nodeIn_lift h)
  have j21 : ¬ NodeIn q₂ q₁ := fun h => i21 (nodeIn_lift h)
  have j13 : ¬ NodeIn q₁ q₃ := fun h => i13 (nodeIn_lift h)
  have j31 : ¬ NodeIn q₃ q₁ := fun h => i31 (nodeIn_lift h)
  have j23 : ¬ NodeIn q₂ q₃ := fun h => i23 (nodeIn_lift h)
  have j32 : ¬ NodeIn q₃ q₂ := fun h => i32 (nodeIn_lift h)
  exact core3 a₁ a₂ a₃ (own_out q12 j12 j21 m₂ a₂.nrep) (own_out q13 j13 j31 m₃ a₃.nrep)
    (own_out q12.symm j21 j12 m₁ a₁.nrep) (own_out q23 j23 j32 m₃ a₃.nrep)
    (own_out q13.symm j31 j13 m₁ a₁.nrep) (own_out q23.symm j32 j23 m₂ a₂.nrep)

end Red

end QRL6V2C

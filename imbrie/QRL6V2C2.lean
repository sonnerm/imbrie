import imbrie.QRL6V2C
import imbrie.QRL6V2CLink
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QXFinal3
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QRYCDist
import imbrie.QUBxTree
import imbrie.QUTreeCover
import imbrie.QPBXTCLinkRun
import imbrie.QRL6
import imbrie.QRL6V2

/-! # QRL6V2C2 · the cell-interval property (`CellIvStmt`) along the run, hence `HallCapR` v2

Round of 2026-12-09, item M9 L6c v2. Log: `QR_L6V2C_log.md`. New file.

**The joint invariant `TW Q`** (a structural tree match of the expression and the actual tree, coarser than
`QPBXTCLink.TM`: any expression over a leaf) records at every colleague `gcons d iv x pr cs` matched to a shell
`σ` the clause `GC Q σ iv pr cs`:
* `iv` (the shell's booking `Σ_t`, in sites) is an interval of sites;
* the leaf sites of the principal part and the connectors lie in `iv`;
* every site of `iv` shares its `Q`-cell with such a leaf site (the cover, `QUTreeCover.gen_hit`);
* every window of `σ` lies in the hull of `iv` (`QPBXTCRows.win_tBook`).
Only the cover depends on `Q`; it passes to coarser partitions (`QPBXTCCover.SC.mono`).

**Proved.** `tw_canon` (legal run, unit box): `TW` at every record of the canonical run; `cellIvStmt`:
`QRL6V2C.CellIvStmt` at every family with a legal run; at the consumer's family `cellIvStmt_F3q`, hence
`l6cW_final` (window-only L6c v2) and **`hallCapR_v2_final`** with no hypothesis beyond the frozen parameters. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP QPRun QPBXM QPBXT QPBXTC QXFinal3

namespace QRL6V2C

open PX.FH QPBXTCCls QPClsWin QRYCDist
  QUBxTree QUTreeCover QPBXTCLink QRL6 QRL6V2

variable {L : ℕ}

/-! ## 1. The clause and the joint match -/

/-- **The colleague clause** at a partition `Q`. -/
def GC (Q : Partition L) (σ : SInfo L) (iv : Finset ℕ) (pr cs : AT) : Prop :=
  (∀ a ∈ iv, ∀ b ∈ iv, ∀ x, a ≤ x → x ≤ b → x ∈ iv) ∧ lsites pr ∪ lsites cs ⊆ iv ∧
    (∀ s ∈ iv, ∃ l ∈ lsites pr ∪ lsites cs, QPBXTCCover.SC Q s l) ∧
    ∀ I ∈ σ.wins, QUBxRowsSrc.WinIn I iv

theorem GC.mono {P Q : Partition L} (hR : P.Refines Q) {σ : SInfo L} {iv : Finset ℕ} {pr cs : AT}
    (h : GC P σ iv pr cs) : GC Q σ iv pr cs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun s hs => ?_, h4⟩
  obtain ⟨l, hl, hc⟩ := h3 s hs
  exact ⟨l, hl, hc.mono hR⟩

mutual
/-- **The joint match** (structural; any expression over a leaf). -/
inductive TW (Q : Partition L) : AT → CEx L → Prop
  | leaf {k : LK} {ms c : ℕ} {iv : Finset ℕ} {e : CEx L} : TW Q (.leaf k ms c iv) e
  | note {y : AT} {m : Note L} {e : CEx L} : TW Q y e → TW Q y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TW Q y e → TW Q y (.conj T e)
  | pinch {y : AT} {e : CEx L} : TW Q y e → TW Q (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TW Q y e → TW Q (.split false y) (.offd e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} : TW Q ys s → TWG Q gs (List.ofFn sh) → TW Q (.word c' sk iv x ys gs) (.word c s n sh)
/-- Colleague lists. -/
inductive TWG (Q : Partition L) : AT → List (CEx L) → Prop
  | nil : TWG Q .gnil []
  | cons {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TW Q pr prin → TWC Q csT (List.ofFn cs) → TWG Q r rest → GC Q σ iv pr csT →
        TWG Q (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- Connector lists. -/
inductive TWC (Q : Partition L) : AT → List (CEx L) → Prop
  | nil : TWC Q .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} : TW Q y e → TWC Q r rest → TWC Q (.ccons y r) (e :: rest)
end

/-- **Coarsening.** -/
theorem TW.mono {P Q : Partition L} (hR : P.Refines Q) {y : AT} {e : CEx L} (h : TW P y e) : TW Q y e :=
  @TW.rec L P (fun y e _ => TW Q y e) (fun y l _ => TWG Q y l) (fun y l _ => TWC Q y l)
    (fun {_ _ _ _ _} => .leaf) (fun _ ih => .note ih) (fun _ ih => .conj ih) (fun _ ih => .pinch ih)
    (fun _ ih => .offd ih) (fun _ _ ih1 ih2 => .word ih1 ih2) .nil
    (fun _ _ _ hg ih1 ih2 ih3 => .cons ih1 ih2 ih3 (hg.mono hR)) .nil (fun _ _ ih1 ih2 => .cons ih1 ih2)
    _ _ h

/-! ## 2. Navigation -/

/-- An occurrence lies strictly below its placement. -/
theorem shO_len {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) : p.length < q.length :=
  @ShO.rec L (fun _ p q _ _ => p.length < q.length) (fun _ p q _ _ => p.length ≤ q.length)
    (fun _ p q _ _ => p.length ≤ q.length)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => by simp at ih; omega) (fun _ ih => by simp at ih; omega)
    (fun _ ih => by simp at ih; omega) (fun _ ih => by simp at ih; omega)
    le_rfl (fun _ ih => by simp at ih; omega) (fun _ ih => by simp at ih; omega)
    (fun _ ih => by simp at ih; omega) (fun _ ih => by simp at ih; omega)
    (fun _ ih => by simp at ih; omega) _ _ _ _ h

/-- The navigation conclusion. -/
def ConclW (Q : Partition L) (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧ GC Q σ iv pr csT) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv, QUY1Tree.sub t p' = some (.leaf k ms c iv)

/-- Colleague-list occurrences extend the placement. -/
theorem shOG_prefix {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L} (h : ShOG l p q σ) : p <+: q :=
  @ShOG.rec L (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem conclW_leaf {Q : Partition L} {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h1 : p <+: q)
    (h2 : p.length < q.length) : ConclW Q t q σ :=
  Or.inr ⟨p, h1, h2, _, _, _, _, hs⟩

theorem conclW_leaf1 {Q : Partition L} {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} {b : ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h : p ++ [b] <+: q) :
    ConclW Q t q σ := by
  refine conclW_leaf hs ((List.prefix_append _ _).trans h) ?_
  have := h.length_le
  simp at this
  omega

theorem navW {Q : Partition L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    ∀ (y t : AT), TW Q y e → QUY1Tree.sub t p = some y → ConclW Q t q σ :=
  @ShO.rec L
    (fun e p q σ h => ∀ (y t : AT), TW Q y e → QUY1Tree.sub t p = some y → ConclW Q t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TWG Q y l → QUY1Tree.sub t p = some y → ConclW Q t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TWC Q y l → QUY1Tree.sub t p = some y → ConclW Q t q σ)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf hs (QRL6V2CLink.shO_prefix h') (shO_len h')
      | note hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf hs (QRL6V2CLink.shO_prefix h') (shO_len h')
      | conj hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | pinch hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | offd hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | word hs' _ => exact ih _ t hs' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclW_leaf1 hs (shOG_prefix h')
      | word _ hg => exact ih _ t hg (QRL6V2CLink.sub_snoc hs rfl))
    (fun y t hT hs => by
      cases hT with
      | cons _ _ _ hg => exact Or.inl ⟨_, _, _, _, _, _, hs, hg⟩)
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hpr _ _ _ => exact ih _ t hpr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hcs _ _ => exact ih _ t hcs (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ _ hr _ => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hy _ => exact ih _ t hy (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hr => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    _ _ _ _ h

/-! ## 3. The clause gives the cell-interval property -/

theorem rootCell_SC {X : State L} {s l : ℕ} (h : QPBXTCCover.SC X.part s l) :
    QUY1Tree.rootCell X s = QUY1Tree.rootCell X l := by
  obtain ⟨hs, hl, he⟩ := h
  simp [QUY1Tree.rootCell, hs, hl, he]

theorem nodeCells_gcons {t : AT} {q : List ℕ} {d : ℕ} {iv : Finset ℕ} {x : ℕ} {pr csT r : AT}
    (hq : QUY1Tree.sub t q = some (.gcons d iv x pr csT r)) (ρ : ℕ → ℕ) :
    nodeCells t ρ q = (lsites pr ∪ lsites csT).image ρ := by
  unfold nodeCells nodeLv
  rw [Finset.union_biUnion, QPBXTCCover.below_cells t _ pr (QRL6V2CLink.sub_snoc hq rfl),
    QPBXTCCover.below_cells t _ csT (QRL6V2CLink.sub_snoc hq rfl), Finset.image_union]

/-- **`GC` at the state's partition gives `CellIv`.** -/
theorem cellIv_of_GC {X : State L} {t : AT} {q : List ℕ} {σ : SInfo L} {d : ℕ} {iv : Finset ℕ}
    {x : ℕ} {pr csT r : AT} (hq : QUY1Tree.sub t q = some (.gcons d iv x pr csT r))
    (hg : GC X.part σ iv pr csT) : CellIv t (QUY1Tree.rootCell X) q σ := by
  intro _
  obtain ⟨hint, hsub, hcov, hwin⟩ := hg
  rw [nodeCells_gcons hq]
  have hL : ∀ s ∈ iv, s < L := fun s hs => by
    obtain ⟨_, _, h, _, _⟩ := hcov s hs; exact h
  -- every site of `iv` has its cell among the node cells
  have hcell : ∀ s ∈ iv, QUY1Tree.rootCell X s ∈ (lsites pr ∪ lsites csT).image (QUY1Tree.rootCell X) := by
    intro s hs
    obtain ⟨l, hl, hc⟩ := hcov s hs
    rw [rootCell_SC hc]
    exact Finset.mem_image_of_mem _ hl
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ c h1 h2 hc1 hc2
    obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.1 h2
    have i₁ := hsub hl₁
    have i₂ := hsub hl₂
    have L₁ := hL _ i₁
    have L₂ := hL _ i₂
    rcases eq_or_lt_of_le hc1 with e | hlt1
    · rw [← e]; exact h1
    rcases eq_or_lt_of_le hc2 with e | hlt2
    · rw [e]; exact h2
    have hcn : c < X.part.n := by
      have : QUY1Tree.rootCell X l₂ < X.part.n := by
        simp only [QUY1Tree.rootCell, L₂, ↓reduceDIte]; exact Fin.isLt _
      omega
    obtain ⟨z, hz⟩ := X.part.cell_nonempty ⟨c, hcn⟩
    have hz' : QUY1Tree.rootCell X z = c := by
      simp only [QUY1Tree.rootCell, z.isLt, ↓reduceDIte, Fin.eta]
      rw [X.part.cellOf_eq hz]
    have lt1 : l₁ < z := by
      have := X.part.cell_lt (j := X.part.cellOf ⟨l₁, L₁⟩) (j' := ⟨c, hcn⟩)
        (by simp only [QUY1Tree.rootCell, L₁, ↓reduceDIte] at hlt1; exact Fin.lt_def.2 hlt1)
        (X.part.mem_cellOf _) hz
      exact this
    have lt2 : z < l₂ := by
      have := X.part.cell_lt (j := ⟨c, hcn⟩) (j' := X.part.cellOf ⟨l₂, L₂⟩)
        (by simp only [QUY1Tree.rootCell, L₂, ↓reduceDIte] at hlt2; exact Fin.lt_def.2 hlt2)
        hz (X.part.mem_cellOf _)
      exact this
    have hzi : (z : ℕ) ∈ iv := hint _ i₁ _ i₂ _ (le_of_lt lt1) (le_of_lt lt2)
    rw [← hz']
    exact hcell _ hzi
  · intro I hI y hy
    obtain ⟨a, ha, b, hb, h1, h2⟩ := hwin I hI
    obtain ⟨hy1, hy2⟩ := hy
    have hb' := hL b hb
    have e1 : a ≤ y.toNat := by omega
    have e2 : y.toNat ≤ b := by omega
    exact ⟨⟨_, hcell a ha, QRL6E.peRoot_mono X e1 (by omega)⟩, ⟨_, hcell b hb,
      QRL6E.peRoot_mono X e2 hb'⟩⟩

/-! ## 4. The run -/

/-- The joint match of a ledger at a partition. -/
structure TWInv (Q : Partition L) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TW Q (T.ord i) (e.ord i)
  pend : ∀ q, TW Q (T.pend q) (e.pend q)
  atom : ∀ a, TW Q (T.atom a) (e.atom a)

theorem twc_map {Q : Partition L} {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TW Q (f a) (g a)) :
    ∀ l : List α, TWC Q (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (twc_map f g h l)

theorem lsites_cChain_mem : ∀ {l : List AT} {x : ℕ}, x ∈ lsites (cChain l) → ∃ y ∈ l, x ∈ lsites y
  | [], x, h => by simp [cChain, lsites] at h
  | y :: l, x, h => by
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, hxz⟩ := lsites_cChain_mem h
      exact ⟨z, List.mem_cons_of_mem _ hz, hxz⟩

theorem subset_foldr_union {α : Type*} [DecidableEq α] :
    ∀ {l : List (Finset α)} {s : Finset α}, s ∈ l → s ⊆ l.foldr (· ∪ ·) ∅
  | [], _, h => by simp at h
  | x :: xs, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (subset_foldr_union h).trans Finset.subset_union_right

theorem sitesN_mono (X : State L) {B B' : Finset (Fin X.part.n)} (h : B ⊆ B') :
    sitesN X B ⊆ sitesN X B' := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_image.2 ⟨z, ?_, rfl⟩
  rw [Partition.mem_phys] at hz ⊢
  exact h hz

section Pass
variable (P : Params) (j : ℕ) {ω : Disorder} {Y : GState L} (T : Trees Y) (e : CExP Y)

/-- **The clause at a new colleague** (state `Y`, partition `Y.st.part`). -/
theorem gc_gen (hP : P.Valid) (hX : WellFormed P ω 0 Y.st) (hC : CGood T)
    (hN : QPBXTCCover.NGood T) (a : Weak.AccIx P Y.st) :
    GC Y.st.part (sinfo P j Y a.1.1 a.1.2) (genOf P T a).iv (genOf P T a).pr (genOf P T a).cs := by
  have hbk := (PX.WeakB.tBook_facts hP hX a).1
  have hint := Y.st.part.phys_interval hbk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv x h1 h2
    obtain ⟨zu, hzu, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨zv, hzv, rfl⟩ := Finset.mem_image.1 hv
    have hx : x < L := lt_of_le_of_lt h2 zv.isLt
    exact Finset.mem_image.2 ⟨⟨x, hx⟩, hint zu zv ⟨x, hx⟩ hzu hzv (Fin.le_def.2 h1) (Fin.le_def.2 h2), rfl⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · refine sitesN_mono Y.st Finset.subset_union_left ?_
      simp only [genOf, prinT] at hx
      split_ifs at hx
      · exact hx
      · exact (hN.ord a.1.1).1 hx
    · obtain ⟨y, hy, hxy⟩ := lsites_cChain_mem hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      refine sitesN_mono Y.st ?_ ((hN.atom b).1 hxy)
      refine subset_trans ?_ Finset.subset_union_right
      exact subset_foldr_union (List.mem_map_of_mem hb)
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, hy, hyS⟩ := gen_hit P T hC a _ (Y.st.part.mem_phys.1 hz)
    refine ⟨y, hyS, z.isLt, y.isLt, ?_⟩
    simp only [Fin.eta]
    rw [Y.st.part.cellOf_eq hy]
  · exact QPBXTCRows.win_tBook P j (QPBXTCRows.book_of_wf hX) (QUBxTreeRun.accIx_shells P a)

theorem tw_prin (hT : TWInv Y.st.part T e) (i : Y.st.ord.idx) :
    TW Y.st.part (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact .leaf
  · exact .offd (hT.ord i)

theorem twg_gens (hP : P.Valid) (hX : WellFormed P ω 0 Y.st) (hC : CGood T) (hN : QPBXTCCover.NGood T)
    (hT : TWInv Y.st.part T e) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    TWG Y.st.part (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  generalize List.ofFn w = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    show TWG _ (.gcons _ _ _ _ _ _) (cshExC P j e _ a.1.1 a.1.2 :: _)
    refine .cons (tw_prin P T e hT a.1.1) ?_ ih (gc_gen P j T hP hX hC hN a)
    show TWC _ (cChain (a.1.2.conns.map T.atom))
      (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
    rw [ofFn_get_map a.1.2.conns e.atom]
    exact twc_map _ _ hT.atom _

theorem tw_seed (hT : TWInv Y.st.part T e) (s : Weak.Seed P Y.st) :
    TW Y.st.part (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hT.ord i
  · exact .pinch (hT.ord i)
  · exact .offd (hT.ord i)
  · exact .leaf
  · exact hT.ord i

theorem tw_word (hP : P.Valid) (hX : WellFormed P ω 0 Y.st) (hC : CGood T) (hN : QPBXTCCover.NGood T)
    (hT : TWInv Y.st.part T e) (w : Weak.Word P Y.st) :
    TW Y.st.part (wordT P T w) (cwordEx P j e w) :=
  .word (tw_seed P j T e hT w.2.1.1) (twg_gens P j T e hP hX hC hN hT w.2.1.2)

/-- **The joint match through the weak pass** (the partition is kept). -/
theorem tw_pass (hP : P.Valid) (hX : WellFormed P ω 0 Y.st) (hC : CGood T) (hN : QPBXTCCover.NGood T)
    (hT : TWInv Y.st.part T e) : TWInv (gpassZ P Y).st.part (passTrees P T) (e.pass P j) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | w
    · exact hT.ord i.1
    · exact tw_word P j T e hP hX hC hN hT w.1
  pend := fun x => by
    refine .note ?_
    rcases x with ((q | i | w | w) | z)
    · exact hT.pend q
    · exact .leaf
    · exact tw_word P j T e hP hX hC hN hT w.1
    · exact .word (hT.pend w.seed) (twg_gens P j T e hP hX hC hN hT w.shells)
    · exact .word .leaf (twg_gens P j T e hP hX hC hN hT z.shells)
  atom := fun x => by
    refine .note ?_
    rcases x with a | i
    · exact hT.atom a
    · exact .pinch (hT.ord i.1)

end Pass

/-- **The joint match through a gated step** (coarsening). -/
theorem tw_step {Z : GState L} (g : GData Z) (hR : Z.st.part.Refines g.out.st.part) {T : Trees Z}
    {e : CExP Z} (hT : TWInv Z.st.part T e) : TWInv g.out.st.part (stepTrees g T) (e.step g) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | q
    · exact .conj ((hT.ord i).mono hR)
    · exact .conj ((hT.pend q.1).mono hR)
  pend := fun q => .note (.conj ((hT.pend q.1).mono hR))
  atom := fun x => by
    refine .note ?_
    rcases x with a | τ
    · exact (hT.atom a.1).mono hR
    · exact .leaf

theorem tw_start (Y0 : GState L) : TWInv Y0.st.part (startTrees Y0) (CExP.start Y0) :=
  ⟨fun _ => .note .leaf, fun _ => .note .leaf, fun _ => .note .leaf⟩

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The joint match along the canonical run** (legal run, unit box). -/
theorem tw_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) :
    ∀ j, TWInv (F.runAt γ ω L j).1.st.part (runTrees F γ ω L j) (texCAt F γ ω L j)
  | 0 => tw_start _
  | j + 1 => by
    have hP : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
    have hinv := QPFacts.run_inv h hω L j
    have ih := tw_canon h hω L j
    have hp := tw_pass (F.Pr γ ω) j _ _ hP hinv.1.wf (cGood_runTrees h hω L j)
      (QPBXTCCover.nGood_runTrees h hω L j) ih
    exact tw_step _ (safeZ_isGated (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) hP.a_mono _ _).strong.coarsen hp

/-- **`CellIvStmt`** for every family with a legal run (on capped shells, which carry the unit box). -/
theorem cellIvStmt_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : CellIvStmt F γ := by
  intro L ω j i t hf q σ hs hne
  rcases navW hs _ _ ((tw_canon h hf.1 L j).ord i) rfl with ⟨d, iv, x, pr, csT, r, hq, hg⟩ |
      ⟨p', hp', hlt, k, ms, c, iv, hleaf⟩
  · exact cellIv_of_GC hq hg hne
  · have : p'.length < (q ++ [0]).length := by simp; omega
    have he : QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0]) = ∅ :=
      QRL6V2CLink.below_empty_of_leaf hleaf (hp'.trans (List.prefix_append _ _)) this
    rw [he] at hne
    exact absurd hne Finset.not_nonempty_empty

end Canon

/-! ## 5. The consumer -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- `CellIvStmt` at the consumer's family. -/
theorem cellIvStmt_F3q {P : DisorderLaw} {γ : ℝ} (hγ : (F3q Crec P).InRange γ) :
    CellIvStmt (F3q Crec P) γ :=
  cellIvStmt_of_legal (QXFinal.legal_X P.densityBound hγ)

/-- **L6c v2, window-only, unconditional.** -/
theorem l6cW_final (P : DisorderLaw) (γ : ℝ) : L6cStmtW Crec P γ :=
  fun hγ => antiChain2W_of_cellIv (by norm_num) (cellIvStmt_F3q hγ)

/-- **`HallCapR` v2, final**: at every `zs ⊇ zsStop₀` and every `ps`, for `cQneed ≤ K_A ≤ KmaxL6`, `p' > 1`,
from the class budgets `ClsBudgetsW` (the frozen input of `HallCapR`). -/
theorem hallCapR_v2_final {P : DisorderLaw} {γ KA p' : ℝ}
    (hγ : (F3q Crec P).InRange γ) (hK : QPDRP9.cQneed (F3q Crec P) ≤ KA) (hKm : KA ≤ KmaxL6)
    (hp : 1 < p') {zs ps : ZsO (F3q Crec P) γ} (hz : QRM7.ZsLe (zsQ₀ Crec P γ) zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallCapR (F3q Crec P) γ (cutQ Crec P γ) (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) (prPaper KA p')
      zs ps :=
  hallCapR_v2_of_W (l6cW_final P γ) hγ hK hKm hp hz hBud

end F3g

end QRL6V2C

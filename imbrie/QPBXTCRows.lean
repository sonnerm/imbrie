import imbrie.QPBXTermsCAsm
import imbrie.QUTreeF3
import imbrie.QPBXRec
import imbrie.QUBxTree
import imbrie.I1RPShell
import imbrie.QLWin
import imbrie.QUTreeConn
import imbrie.QUBxRowsSrc
import imbrie.QUBxGeo

/-! # QPBXTCRows · ROWS-ALL over `CLEx` (work order `BX_workorder5_termsC.md` §2 row C7)

**Statement.** `rowsAll_F3`: `QPBXTC.RowsAllStmtC (QXFinal3.F3 P q) γ (2/3)` for every `γ` in range
(general form: `rowsAll_of_legal`, under `FC.LegalRunHyp` and `s ≤ 12`, every `θ`).

**Route.** Every row of a term of `ltYC` is a row `krows σ` of an exposed shell tag `σ`
(`shellRows`, `mtrans` only repeats or drops rows). The exposed shells of `texShellAtC` are
* the root `σ₀ = sinfo j i t`, and
* the shells of the principal's expression `(texCAt j).ord i` (formed at clocks `< j`, connectors
  included: `cshExC` exposes `e.atom`).
The proof is the pattern of `QUTreeWord.wGood_run`, with tags in place of trees:
* `CWin SO e` (every exposed shell of `e` satisfies `SO`) and `CAll SO τ` (the same for the
  labeled monomial) pass through `labelingsC` (`labelingsC_all`) and `toL` (`shellRows_toL`);
* `CGood m e`: every exposed shell of the expression of every record (pending record, atom) has
  clock `< m` and row windows in the hull of the record's booking sites (`sitesN`); it is carried
  along `CExP.pass` and `CExP.step` (`cgood_pass`, `cgood_step`, `cgood_texCAt`), exactly as
  `WGood`. The one geometric input is `win_tBook`: the largest window `winS (dl t) (dr t)` of an
  admissible shell `t` of `i` lies in the sites of `Σ_t` (`QLWin.leftIn_of_RL` reproved for raw
  indices; `Book Y` from `WellFormed`);
* at the root, the booking of `i` lies in `ctxG` (`QUBxRowsSrc.mem_ctxG_of_book`) and so do the
  bookings of the connectors of `t` (`QUTreeConn.sites_in_ctx`, `s ≤ 12`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP QPBXT QPBXTC QUBxTree

namespace QPBXTCRows

variable {L : ℕ}

/-! ## 1. Predicates on the exposed shells -/

/-- **Every exposed shell of a monomial satisfies `SO`** (opaque old subtrees and residuals are not
descended: `labelingsC` makes them opaque). -/
def CWin (SO : SInfo L → Prop) : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .pinch e => CWin SO e
  | .offd e => CWin SO e
  | .res .. => True
  | .conj _ e => CWin SO e
  | .word _ s _ sh => CWin SO s ∧ ∀ k, CWin SO (sh k)
  | .shell σ _ _ p _ _ cs => SO σ ∧ CWin SO p ∧ ∀ k, CWin SO (cs k)
  | .note _ e => CWin SO e

theorem CWin.mono {SO SO' : SInfo L → Prop} (h : ∀ σ, SO σ → SO' σ) :
    ∀ e : CEx L, CWin SO e → CWin SO' e
  | .tex _, _ => trivial
  | .leaf _ _, _ => trivial
  | .pinch e, he => CWin.mono h e he
  | .offd e, he => CWin.mono h e he
  | .res .., _ => trivial
  | .conj _ e, he => CWin.mono h e he
  | .word _ s _ sh, he => ⟨CWin.mono h s he.1, fun k => CWin.mono h (sh k) (he.2 k)⟩
  | .shell σ _ _ p _ _ cs, he =>
      ⟨h σ he.1, CWin.mono h p he.2.1, fun k => CWin.mono h (cs k) (he.2.2 k)⟩
  | .note _ e, he => CWin.mono h e he

/-- **Every shell tag of a labeled monomial satisfies `SO`.** -/
def CAll (SO : SInfo L → Prop) : CLEx L → Prop
  | .opq _ => True
  | .un k _ _ _ a => (match k with
      | .shell σ _ _ _ _ => SO σ
      | _ => True) ∧ CAll SO a
  | .word _ _ _ _ a0 _ _ _ _ as => CAll SO a0 ∧ ∀ k, CAll SO (as k)
  | .shell σ _ _ _ _ _ a0 _ _ _ _ _ as => SO σ ∧ CAll SO a0 ∧ ∀ k, CAll SO (as k)

/-- **The labelings of an `SO`-monomial carry only `SO`-tags** (any plan). -/
theorem labelingsC_all (pl : PlanC L) (SO : SInfo L → Prop) :
    ∀ e : CEx L, CWin SO e → ∀ a ∈ labelingsC pl e, CAll SO a
  | .tex e, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .leaf k X, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .res lg e n sh D, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .pinch e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_all pl SO e h b hb⟩
  | .offd e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_all pl SO e h b hb⟩
  | .conj T e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_all pl SO e h b hb⟩
  | .note m e, h, a, ha => by
      by_cases hc : pl.cut m = true
      · simp only [labelingsC, hc, ite_true, List.mem_singleton] at ha; subst ha; trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        exact ⟨trivial, labelingsC_all pl SO e h b hb⟩
  | .word c s m sh, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨labelingsC_all pl SO s h.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CAll SO (f k).2
      rw [← hfk]
      exact labelingsC_all pl SO (sh k) (h.2 k) b hb
  | .shell σ c κ0 p n nums cs, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨h.1, labelingsC_all pl SO p h.2.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CAll SO (f k).2
      rw [← hfk]
      exact labelingsC_all pl SO (cs k) (h.2.2 k) b hb

/-- `mtrans` only repeats or drops the rows of its input. -/
theorem mem_mtrans (val : QPT2Cat.KRow → ℝ) :
    ∀ (l : List QPT2Cat.KRow) (r : QPT2Cat.KRow), r ∈ mtrans val l → r ∈ l := by
  intro l r hr
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans] at hr
  · simp only [mtrans] at hr
    split_ifs at hr <;> simp_all
  · simp only [mtrans] at hr
    split_ifs at hr <;> simp_all
  · simp only [mtrans] at hr
    generalize hf : [a, b, c].filter (fun h => decide (val h ≠ 0)) = f at hr
    have hsub : ∀ x ∈ f, x ∈ [a, b, c] := fun x hx => by
      rw [← hf] at hx; exact List.mem_of_mem_filter hx
    rcases f with _ | ⟨x, _ | ⟨y, _ | ⟨z, f⟩⟩⟩
    · simp at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hsub _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | h
      · exact hsub _ (by simp)
      · exact hsub _ (by simp)
      · split_ifs at h <;> subst h <;> exact hsub _ (by simp)
    · exact hsub _ (by simpa using hr)
  · simpa [mtrans] using hr

/-- **The shell tags of the rows of the shadow** satisfy `SO` if every tag of the labeled monomial
does. -/
theorem shellRows_toL (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (SO : SInfo L → Prop) :
    ∀ τ : CLEx L, CAll SO τ → ∀ p ∈ shellRows plusAt val (CLEx.toL τ),
      SO p.1 ∧ ∀ r ∈ p.2, ∃ z z', r ∈ krows p.1 plusAt z z'
  | .opq _, _, p, hp => by simp [CLEx.toL, shellRows] at hp
  | .un k S z z' a, h, p, hp => by
      simp only [CLEx.toL, shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact shellRows_toL plusAt val SO a h.2 p hp
      · cases k with
        | shell σ c κ ps ns =>
            simp only [List.mem_singleton] at hp
            subst hp
            exact ⟨h.1, fun r hr => ⟨z, z', mem_mtrans val _ r hr⟩⟩
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, h, p, hp => by
      simp only [CLEx.toL, shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact shellRows_toL plusAt val SO a0 h.1 p hp
      · exact shellRows_toL plusAt val SO (as k) (h.2 k) p hp
  | .shell σ c κ0 S0 z0 z0' a0 n nums S z z' as, h, p, hp => by
      simp only [CLEx.toL, shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn,
        List.mem_singleton] at hp
      rcases hp with (hp | hp) | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact shellRows_toL plusAt val SO a0 h.2.1 p hp
      · subst hp; exact ⟨h.1, fun r hr => ⟨z0, z0', mem_mtrans val _ r hr⟩⟩
      · exact shellRows_toL plusAt val SO (as k) (h.2.2 k) p hp

/-- The rows of a shell node: clock `σ.clock`, window one of `σ.wins`. -/
theorem krows_spec (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) (r : QPT2Cat.KRow)
    (hr : r ∈ krows σ plusAt z z') : r.t = σ.clock ∧ r.I ∈ σ.wins := by
  obtain ⟨I, hI, rfl⟩ := List.mem_map.1 hr
  exact ⟨rfl, hI⟩

/-! ## 2. Geometry: the largest window of an admissible shell lies in `Σ_t` -/

section Geo
open I1RPShell QLWin

variable {Y : GState L}

/-- `QLWin.leftIn_of_RL` for raw indices (booking and connector booking inside `K`). -/
theorem leftIn_conn (hb : Book Y) {K : Finset (Fin L)} {g : Y.st.ord.idx} {j : Y.st.aIdx} {l : ℕ}
    (hbk : Y.st.part.phys (Y.st.ord.entry g).book ⊆ K)
    (hjK : Y.st.part.phys (Y.st.atom j).book ⊆ K)
    (hcn : j ∈ Weak.conn Y.st g) (h : RL Y.st g j l) :
    LeftIn K Y.st.part (Y.st.ord.entry g).book (l + 1) := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  refine ⟨by omega, fun c h1 h2 => ?_⟩
  by_cases hc : lo (Y.st.ord.entry g).book ≤ c.val
  · exact (Y.st.part.cell_subset_phys (mem_of_lohi (hb.ord g) ⟨hc, h2⟩)).trans hbk
  · have hmem : c ∈ (Y.st.atom j).book :=
      (hb.pos j hp).2 i i2 c hiB hi2 (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
    exact (Y.st.part.cell_subset_phys hmem).trans hjK

/-- The mirror of `leftIn_conn`. -/
theorem rightIn_conn (hb : Book Y) {K : Finset (Fin L)} {g : Y.st.ord.idx} {j : Y.st.aIdx} {r : ℕ}
    (hbk : Y.st.part.phys (Y.st.ord.entry g).book ⊆ K)
    (hjK : Y.st.part.phys (Y.st.atom j).book ⊆ K)
    (hcn : j ∈ Weak.conn Y.st g) (h : RR Y.st g j r) :
    RightIn K Y.st.part (Y.st.ord.entry g).book (r + 1) := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  refine ⟨by have := i.isLt; omega, fun c h1 h2 => ?_⟩
  by_cases hc : c.val ≤ hi (Y.st.ord.entry g).book
  · exact (Y.st.part.cell_subset_phys (mem_of_lohi (hb.ord g) ⟨h1, hc⟩)).trans hbk
  · have hmem : c ∈ (Y.st.atom j).book :=
      (hb.pos j hp).2 i2 i c hi2 hiB (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
    exact (Y.st.part.cell_subset_phys hmem).trans hjK

/-- **The largest window of an admissible shell lies in the sites of `Σ_t`.** -/
theorem winIn_tBook (hb : Book Y) {g : Y.st.ord.idx} {t : ShellIx Y.st.aIdx}
    (ht : t ∈ Weak.shells Y.st g) :
    WinIn (Y.st.part.phys (Weak.tBook Y.st g t)) Y.st.part (Y.st.ord.entry g).book (dl t) (dr t) := by
  have hbk : Y.st.part.phys (Y.st.ord.entry g).book ⊆ Y.st.part.phys (Weak.tBook Y.st g t) :=
    Y.st.part.phys_mono (QUTreeWord.book_sub_tBook _ _ _)
  have hjK : ∀ j ∈ t.conns, Y.st.part.phys (Y.st.atom j).book ⊆
      Y.st.part.phys (Weak.tBook Y.st g t) := fun j hj =>
    Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ hj)
  have h0 := winIn_zero (hb.ord g) hbk
  have hA := (mem_shells_iff Y.st g t).1 ht
  cases t with
  | base => exact h0
  | oneL l j =>
      exact ⟨leftIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1 hA.2, h0.2⟩
  | oneR r j =>
      exact ⟨h0.1, rightIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1 hA.2⟩
  | mixD l r j =>
      exact ⟨leftIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1 hA.2.1,
        rightIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1 hA.2.2⟩
  | mixBC l r j k =>
      exact ⟨leftIn_conn hb hbk (hjK k (by simp [ShellIx.conns])) hA.1.2 hA.2.2,
        rightIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1.1 hA.2.1⟩
  | mixBE l r j k =>
      exact ⟨leftIn_conn hb hbk (hjK k (by simp [ShellIx.conns])) hA.1.2 hA.2.2,
        rightIn_conn hb hbk (hjK j (by simp [ShellIx.conns])) hA.1.1 hA.2.1⟩

/-- A window whose cells lie in `K` has its sites in `K`. -/
theorem winS_sub_of_winIn {Pt : Partition L} {B : Finset (Fin Pt.n)} {K : Finset (Fin L)} {l r : ℕ}
    (hB : B.Nonempty) (h : WinIn K Pt B l r) : winS Pt B l r ⊆ K := by
  intro s hs
  rw [mem_winS] at hs
  exact h.sub hB (Pt.cellOf s) hs.1 hs.2 (Pt.mem_cellOf s)

/-- The hull of a nonempty set of sites inside `K` has its ends in the sites of `K`. -/
theorem winIn_ivOf {W K : Finset (Fin L)} (hW : W.Nonempty) (hK : W ⊆ K) :
    QUBxRowsSrc.WinIn (QPBXT.ivOf W) (K.image fun i : Fin L => i.val) := by
  have e1 : (QPBXT.ivOf W).lo = ((W.min' hW : Fin L) : ℕ) := by unfold QPBXT.ivOf; split_ifs; rfl
  have e2 : (QPBXT.ivOf W).hi = ((W.max' hW : Fin L) : ℕ) := by unfold QPBXT.ivOf; split_ifs; rfl
  refine ⟨(W.min' hW : ℕ), Finset.mem_image.2 ⟨_, hK (W.min'_mem hW), rfl⟩,
    (W.max' hW : ℕ), Finset.mem_image.2 ⟨_, hK (W.max'_mem hW), rfl⟩, ?_, ?_⟩
  · rw [e1]
  · rw [e2]

/-- **Every row window of `sinfo` lies in the hull of the sites of `Σ_t`.** -/
theorem win_tBook (P : Params) (j : ℕ) (hb : Book Y) {g : Y.st.ord.idx} {t : ShellIx Y.st.aIdx}
    (ht : t ∈ Weak.shells Y.st g) :
    ∀ I ∈ (sinfo P j Y g t).wins, QUBxRowsSrc.WinIn I (sitesN Y.st (Weak.tBook Y.st g t)) := by
  intro I hI
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hI
  have hBn : (Y.st.ord.entry g).book.Nonempty := (hb.ord g).1
  have hn : 0 < Y.st.part.n := by
    obtain ⟨c, -⟩ := hBn
    exact Fin.pos c
  have hdl := QPBXR1.depths_le t p hp
  have h1 : winS Y.st.part (Y.st.ord.entry g).book p.1 p.2 ⊆
      winS Y.st.part (Y.st.ord.entry g).book (dl t) (dr t) :=
    QPBXR1.winS_mono _ _ hdl.1 hdl.2
  have h2 := winS_sub_of_winIn hBn (winIn_tBook hb ht)
  exact winIn_ivOf (QPBXR1.winS_nonempty _ _ _ _ hn) (h1.trans h2)

end Geo

/-! ## 3. The invariant along the run -/

/-- **A shell tag formed before `m`, with its row windows in the hull of `B`.** -/
def SOB (m : ℕ) (B : Finset ℕ) (σ : SInfo L) : Prop :=
  σ.clock < m ∧ ∀ I ∈ σ.wins, QUBxRowsSrc.WinIn I B

theorem WinIn_mono {I : PP.Iv} {B B' : Finset ℕ} (h : B ⊆ B') (hI : QUBxRowsSrc.WinIn I B) :
    QUBxRowsSrc.WinIn I B' := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hI
  exact ⟨a, h ha, b, h hb, h1, h2⟩

theorem SOB.mono {m m' : ℕ} {B B' : Finset ℕ} (hm : m ≤ m') (hB : B ⊆ B') {σ : SInfo L}
    (h : SOB m B σ) : SOB m' B' σ :=
  ⟨lt_of_lt_of_le h.1 hm, fun I hI => WinIn_mono hB (h.2 I hI)⟩

/-- Every exposed shell of `e` is formed before `m` and has its windows in the hull of `B`. -/
abbrev WC (m : ℕ) (B : Finset ℕ) (e : CEx L) : Prop := CWin (SOB m B) e

theorem WC.mono {m m' : ℕ} {B B' : Finset ℕ} (hm : m ≤ m') (hB : B ⊆ B') {e : CEx L}
    (h : WC m B e) : WC m' B' e :=
  CWin.mono (fun _ hσ => SOB.mono hm hB hσ) e h

/-- **The invariant**: every exposed shell of the expression of every record, pending record and
atom is formed before `m` and has its row windows in the hull of the record's booking sites
(pending: its base), as `QUTreeWord.WGood`. -/
structure CGood {Y : GState L} (m : ℕ) (e : CExP Y) : Prop where
  ord : ∀ i, WC m (sitesN Y.st (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, WC m (sitesN Y.st (Y.st.pend.entry q).base) (e.pend q)
  atom : ∀ j, WC m (sitesN Y.st (Y.st.atom j).book) (e.atom j)

theorem cgood_start (Y : GState L) (m : ℕ) : CGood m (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {m : ℕ} {e : CExP Y}

theorem cshell_win (hb : I1RPShell.Book Y) (hj : j < m) (h : CGood m e) (x : Weak.AccIx P Y.st) :
    WC m (sitesN Y.st (Weak.tBook Y.st x.1.1 x.1.2)) (cshellEx P j e x) := by
  have hsh := (PX.WeakB.acc_facts P x).2
  refine ⟨⟨hj, win_tBook P j hb hsh⟩, ?_, fun k => ?_⟩
  · exact WC.mono le_rfl (QUBxGeo.sitesN_mono (QUTreeWord.book_sub_tBook _ _ _)) (h.ord _)
  · exact WC.mono le_rfl (QUBxGeo.sitesN_mono (QUTreeWord.conn_sub_tBook _ _ _
      (List.get_mem _ _))) (h.atom _)

theorem cseed_win (h : CGood m e) (s : Weak.Seed P Y.st) :
    WC m (sitesN Y.st (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact WC.mono le_rfl (QUBxGeo.sitesN_mono (QUTreeWord.book_sub_base _ _)) (h.ord i)

theorem cword_win (hb : I1RPShell.Book Y) (hj : j < m) (h : CGood m e) (w : Weak.Word P Y.st) :
    WC m (sitesN Y.st (Weak.wBook P Y.st w)) (cwordEx P j e w) := by
  refine ⟨?_, fun k => ?_⟩
  · exact WC.mono le_rfl (QUBxGeo.sitesN_mono Finset.subset_union_left) (cseed_win P j h _)
  · exact WC.mono le_rfl (QUBxGeo.tBook_sub_wBook P w k) (cshell_win P j hb hj h _)

theorem cgood_pass (hb : I1RPShell.Book Y) (hj : j < m) (h : CGood m e) : CGood m (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact cword_win P j hb hj h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact cword_win P j hb hj h w.1
    · refine ⟨?_, fun k => ?_⟩
      · exact WC.mono le_rfl (QUBxGeo.sitesN_mono Finset.subset_union_left) (h.pend _)
      · exact WC.mono le_rfl (QUTreeWord.shell_sub_ext P w.shells _ k)
          (cshell_win P j hb hj h (w.shells k))
    · refine ⟨trivial, fun k => ?_⟩
      exact WC.mono le_rfl (QUTreeWord.shell_sub_ext P z.shells _ k)
        (cshell_win P j hb hj h (z.shells k))
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end Pass

section Step
variable {Z : GState L} (g : GData Z) {m : ℕ} {e : CExP Z}

theorem cgood_step (h : CGood m e) : CGood m (e.step g) where
  ord := by
    rintro (i | q)
    · exact WC.mono le_rfl (QUTreeWord.sitesN_rebook g _) (h.ord i)
    · exact WC.mono le_rfl (QUTreeWord.sitesN_rebook g _) (h.pend q.1)
  pend q := WC.mono le_rfl (QUTreeWord.sitesN_rebook g _) (h.pend q.1)
  atom := by
    rintro (a | τ)
    · exact WC.mono le_rfl (QUTreeWord.sitesN_rebook g _) (h.atom a.1)
    · exact trivial

end Step

theorem CGood.mono_m {Y : GState L} {m m' : ℕ} {e : CExP Y} (h : CGood m e) (hm : m ≤ m') :
    CGood m' e :=
  ⟨fun i => WC.mono hm subset_rfl (h.ord i), fun q => WC.mono hm subset_rfl (h.pend q),
    fun a => WC.mono hm subset_rfl (h.atom a)⟩

/-- `Book` from well-formedness (J2). -/
theorem book_of_wf {P : Params} {ω : Disorder} {o : ℤ} {Y : GState L}
    (hW : WellFormed P ω o Y.st) : I1RPShell.Book Y where
  ord := fun i => (hW.j2.ord i).2.2
  anchor := fun i => (hW.j2.ord i).2.1
  pos := fun a ha => by
    obtain ⟨p, x, α, I0, hk⟩ := ha
    exact (hW.j2.pos a p x α I0 hk).2.2.1

section Run
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The invariant along the canonical run** (`FC.LegalRunHyp`, for `Book` at every step). -/
theorem cgood_texCAt (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) : ∀ j : ℕ, CGood j (texCAt F γ ω L j)
  | 0 => cgood_start _ _
  | j + 1 => by
      have ih := (cgood_texCAt h hω L j).mono_m (Nat.le_succ j)
      have hinv := QPFacts.run_inv h hω L j
      have hb : I1RPShell.Book (F.runAt γ ω L j).1 := book_of_wf hinv.1.wf
      exact cgood_step _ (cgood_pass (F.Pr γ ω) j hb (Nat.lt_succ_self j) ih)

end Run

/-! ## 4. The root and ROWS-ALL -/

/-- A member of a `foldr` union lies in one of the members. -/
theorem mem_foldr_union {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)) (x : α), x ∈ l.foldr (· ∪ ·) ∅ → ∃ s ∈ l, x ∈ s
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨s, hs, hxs⟩ := mem_foldr_union l x h
        exact ⟨s, List.mem_cons_of_mem _ hs, hxs⟩

/-- **The root tag**: formed at clock `≤ j`, row windows inside the context interval `ctx`. -/
def SOR (ctx : PP.Iv) (j : ℕ) (σ : SInfo L) : Prop :=
  σ.clock ≤ j ∧ ∀ I ∈ σ.wins, ctx.lo ≤ I.lo ∧ I.hi ≤ ctx.hi

theorem sor_of_sob {ctx : PP.Iv} {j : ℕ} {B : Finset ℕ} (hB : ∀ y ∈ B, ctx.lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ ctx.hi)
    {σ : SInfo L} (h : SOB j B σ) : SOR ctx j σ := by
  refine ⟨h.1.le, fun I hI => ?_⟩
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h.2 I hI
  exact ⟨(hB a ha).1.trans h1, h2.trans (hB b hb).2⟩

section Root
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **ROWS-ALL over `CLEx`**, for any family with `FC.LegalRunHyp` and `s ≤ 12`, any stop
threshold. -/
theorem rowsAll_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hs : (F.P γ).s ≤ 12) (θ : ℝ) : RowsAllStmtC F γ θ := by
  intro L ω j i t hf τ hτ p hp r hr
  have hinv := QPFacts.run_inv h hf.1 L j
  have hW : WellFormed (F.Pr γ ω) ω 0 (QPT2Cover.St F γ ω L j) := hinv.1.wf
  have hb : I1RPShell.Book (F.runAt γ ω L j).1 := book_of_wf hW
  have ht : t ∈ Weak.shells (QPT2Cover.St F γ ω L j) i :=
    (Finset.mem_filter.1 hf.2.2.2.2.1).1
  set ctx := ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (QPT2Cover.St F γ ω L j) i with hctx
  -- the booking of `i` lies in the context
  have hbook : ∀ y ∈ sitesN (QPT2Cover.St F γ ω L j) ((QPT2Cover.St F γ ω L j).ord.entry i).book,
      ctx.lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ ctx.hi := fun y hy =>
    QUBxRowsSrc.mem_ctxG_of_book (F.Pr γ ω) (F.runAt γ ω L j).2 (QPT2Cover.St F γ ω L j) i hy
  -- so does the booking of `Σ_t`
  have htb : ∀ y ∈ sitesN (QPT2Cover.St F γ ω L j)
      (Weak.tBook (QPT2Cover.St F γ ω L j) i t), ctx.lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ ctx.hi := by
    intro y hy
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hy
    have hc := (Partition.mem_phys _).1 hs'
    unfold Weak.tBook at hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hbook _ (Finset.mem_image.2 ⟨s, (Partition.mem_phys _).2 hc, rfl⟩)
    · obtain ⟨B, hB, hcB⟩ := mem_foldr_union _ _ hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hB
      obtain ⟨hA, hAB, hcard⟩ := QUTreeConn.conn_facts hW ht ha
      have hcard' : ((QPT2Cover.St F γ ω L j).atom a).book.card ≤
          12 * (F.Pr γ ω).a (QPT2Cover.St F γ ω L j).k :=
        hcard.trans (Nat.mul_le_mul_right _ hs)
      exact QUTreeConn.sites_in_ctx (F.Pr γ ω) hinv.2.1.part hinv.2.2.cells_disjoint i
        (hW.j2.ord i).2.2 hA hAB hcard'
        (Finset.mem_image.2 ⟨s, (Partition.mem_phys _).2 hcB, rfl⟩)
  -- the root
  have hroot : CWin (SOR ctx j) (texShellAtC F γ ω L j i t) := by
    refine ⟨⟨le_rfl, fun I hI => ?_⟩, ?_, fun k => trivial⟩
    · obtain ⟨a, ha, b, hb', h1, h2⟩ := win_tBook (F.Pr γ ω) j hb ht I hI
      exact ⟨(htb a ha).1.trans h1, h2.trans (htb b hb').2⟩
    · exact CWin.mono (fun σ hσ => sor_of_sob hbook hσ) _ ((cgood_texCAt h hf.1 L j).ord i)
  have hall : CAll (SOR ctx j) τ := labelingsC_all _ _ _ hroot τ hτ
  obtain ⟨hp1, hp2⟩ := shellRows_toL _ _ _ τ hall p hp
  obtain ⟨z, z', hr'⟩ := hp2 r hr
  obtain ⟨e1, e2⟩ := krows_spec _ _ _ _ _ hr'
  have := hp1.2 r.I e2
  exact ⟨e1 ▸ hp1.1, this.1, this.2⟩

end Root

/-- **ROWS-ALL at `F3`** (`BX_workorder5_termsC.md` §2 row C7). -/
theorem rowsAll_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3 P q).InRange γ) :
    RowsAllStmtC (QXFinal3.F3 P q) γ (2 / 3) :=
  rowsAll_of_legal (QXFinal.legal_X P.densityBound hγ) (QUTreeF3.s_le_F3 P q γ) _

end QPBXTCRows

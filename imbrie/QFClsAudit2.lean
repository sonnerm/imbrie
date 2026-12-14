import imbrie.QFClsTrP
import imbrie.QFClsKxR
import imbrie.QFClsB0
import imbrie.QFClsRA
import imbrie.QFClsAudit1
import imbrie.QRL6F
import imbrie.QFClsTrS
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6
import imbrie.QPT2Cover
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPT2CatCode

/-! # QFClsAudit2 · cls lead audit, round 2: the round-2 pieces at their consumers; nodes below a pinch

QA workflow, lead `cls`, round 2 audit (2026-12-10). Log: `QF_CLS_log_r2.md`. New file; nothing existing edited.

1. **Zero transport and the pinch** (pure). A zero value stays zero up any frame path (`zeroTransport`). A node
   killed by `dph K` below a pinch frame, with only `FrameKill K` frames in between, makes the whole term zero
   (`pinch_kills`). Hence **every shell node below a pinch is floating** (`under_pinch_floating`): in a surviving
   term, at each active site `y` of the node some frame between the node and the pinch is not `FrameKill {y}`,
   i.e. (`not_frameKill`) a conjugation or an off-path operand of a word is not block-diagonal at `y`. In the run,
   every shell node inside an interior connector (atom `.pinch (e.ord i)`, `QPBXTermsCRun.cexPassAtom`) or inside a
   diagonal seed (`.pinch (e.ord s)`, `cseedEx`) is below a pinch.
2. **Transport at the run** (`transport_run`). Row origin (`QFClsKxR.rowOrigin`, through `QRL6F.pfTagP_map_snd`),
   the root's shape (`root_shape`: opaque connectors) and Tr1–Tr6 (`QFClsTrP`) compose: every non-root tagged row
   of a surviving term of a capped shell is a row of a node `N` with `τ = shell σ0 … (plugAll fs N) …`, and for every
   site set `K`: (F2) frames `FrameBD K`, node passive on `K ⊆ S_N` ⇒ root passive on `K ∩ S0`; (F1) frames
   `FrameKill K`, node active at `y ∈ K ∩ S_N`, `K ⊆ S0` ⇒ root active at a site of `K`. Only the frame
   conditions remain open.
3. **B0′ and `RootActIn` at the consumer** (`F3g`): `side_F3g_B0` (`QFClsAudit1.side_F3g` at `cutYO (2/3)`, `zsQ₀`,
   with its `(act h).Nonempty` supplied by `QFClsB0.act_nonempty_of_rowsAt` from `TailOrGroup15`'s own
   hypotheses); `rootAct_point_F3g` (a root-active site projects into `rootActP ∩ projRoot`, the memberships the
   tails of `TailOrGroup15` ask for).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsAudit2

open CLEx QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS

/-! ## 1. Zero transport; nodes below a pinch are floating (pure) -/

section Frames
variable {L : ℕ}

theorem plugAll_append (fs1 fs2 : List (Frame L)) (a : CLEx L) :
    plugAll (fs1 ++ fs2) a = plugAll fs1 (plugAll fs2 a) := by
  induction fs1 with
  | nil => rfl
  | cons f fs ih => simp only [List.cons_append, plugAll, ih]

theorem uop_zero (k : UKind L) : k.op (0 : Op L) = 0 := by
  cases k with
  | pinch => ext u v; simp [UKind.op, PX.pinch]
  | offd => ext u v; simp [UKind.op, PX.pinch]
  | conj T => simp [UKind.op]
  | note m => rfl
  | shell σ c κ n cs => exact QFClsTrP.shellHom_zero_op c (fun u v => κ u v)

/-- A zero child gives a zero node, for every frame. -/
theorem plug_zero (f : Frame L) {a : CLEx L} (ha : lEvalC a = 0) : lEvalC (f.plug a) = 0 := by
  cases f with
  | un k S z z' =>
      show k.op (QPBXW.cmp S z z' (lEvalC a)) = 0
      rw [ha, w8_cmp_zero]
      exact uop_zero k
  | wseed c S0 z0 z0' m S z z' as =>
      show ((c : ℝ) : ℂ) • QPBXMono.G (QPBXW.cmp S0 z0 z0' (lEvalC a))
        (fun k => QPBXW.cmp (S k) (z k) (z' k) (lEvalC (as k))) = 0
      rw [ha, w8_cmp_zero, w8_G_zero_seed, smul_zero]
  | wgen c S0 z0 z0' a0 m S z z' as k =>
      show ((c : ℝ) : ℂ) • QPBXMono.G (QPBXW.cmp S0 z0 z0' (lEvalC a0))
        (fun k' => QPBXW.cmp (S k') (z k') (z' k') (lEvalC (Function.update as k a k'))) = 0
      have hk : (fun k' => QPBXW.cmp (S k') (z k') (z' k') (lEvalC (Function.update as k a k'))) k = 0 := by
        simp [ha, w8_cmp_zero]
      rw [w8_G_zero_shell _ _ k hk, smul_zero]
  | sprin σ c κ0 S0 z0 z0' n nums S z z' as =>
      show QPBXMono.shellHom c (κ0 * ∏ k, numF (nums k) (QPBXW.cmp (S k) (z k) (z' k) (lEvalC (as k))))
        (QPBXW.cmp S0 z0 z0' (lEvalC a)) = 0
      rw [ha, w8_cmp_zero]
      exact QFClsTrP.shellHom_zero_op c _
  | sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k =>
      have hp : (∏ k', numF (nums k') (QPBXW.cmp (S k') (z k') (z' k')
          (lEvalC (Function.update as k a k')))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [ha, w8_cmp_zero, w8_numF_zero])
      show QPBXMono.shellHom c (κ0 * ∏ k', numF (nums k') (QPBXW.cmp (S k') (z k') (z' k')
          (lEvalC (Function.update as k a k')))) (QPBXW.cmp S0 z0 z0' (lEvalC a0)) = 0
      rw [hp, mul_zero]
      exact w8_shellHom_zero_ker c _

/-- **Zero transport**: a zero value stays zero up any frame path. -/
theorem zeroTransport (fs : List (Frame L)) {a : CLEx L} (ha : lEvalC a = 0) :
    lEvalC (plugAll fs a) = 0 := by
  induction fs with
  | nil => exact ha
  | cons f fs ih => exact plug_zero f ih

/-- **A pinch kills a dephased-zero path**: a subterm killed by `dph K`, below a pinch frame with only
`FrameKill K` frames in between, makes the whole term zero. -/
theorem pinch_kills (fs1 fs2 : List (Frame L)) (S : Finset (Fin L)) (z z' : Config L)
    {K : Finset (Fin L)} {a : CLEx L} (h2 : ∀ f ∈ fs2, FrameKill K f)
    (ha : QFClsPin.dph K (lEvalC a) = 0) :
    lEvalC (plugAll (fs1 ++ Frame.un .pinch S z z' :: fs2) a) = 0 := by
  rw [plugAll_append]
  apply zeroTransport
  show PX.pinch (QPBXW.cmp S z z' (lEvalC (plugAll fs2 a))) = 0
  exact QFClsTrP.pinch_eq_zero_of_dph (QFClsTrP.dph_cmp_zero_of (QFClsTrP.killTransport L K fs2 a h2 ha))

/-- **Shell nodes below a pinch are floating** (Lean form of the `cls-r2-cn` paper claim): in a surviving term,
a shell node active at `y ∈ S0` that sits below a pinch has, between itself and the pinch, a frame that is not
`FrameKill {y}`. -/
theorem under_pinch_floating (fs1 fs2 : List (Frame L)) (S' : Finset (Fin L)) (w w' : Config L)
    (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L))
    (z z' : Fin n → Config L) (as : Fin n → CLEx L) {y : Fin L} (hyS : y ∈ S0) (hy : z0 y ≠ z0' y)
    (hne : lEvalC (plugAll (fs1 ++ Frame.un .pinch S' w w' :: fs2)
      (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as)) ≠ 0) :
    ∃ f ∈ fs2, ¬ FrameKill {y} f := by
  by_contra hall
  apply hne
  refine pinch_kills fs1 fs2 S' w w' (fun f hf => ?_)
    (QFClsTrP.shellKill L {y} σ c κ0 S0 z0 z0' a0 n nums S z z' as y (Finset.mem_singleton_self y) hyS hy)
  by_contra hk
  exact hall ⟨f, hf, hk⟩

/-- **The frames that fail `FrameKill`**: a conjugation by a non-block-diagonal unitary, or a word frame with a
non-block-diagonal off-path operand (seed or another generator). Pinch, off-diagonal, note, unary-shell and
shell frames never fail. -/
theorem not_frameKill {K : Finset (Fin L)} {f : Frame L} (h : ¬ FrameKill K f) :
    (∃ (T : Op L) (S : Finset (Fin L)) (z z' : Config L),
        f = .un (.conj T) S z z' ∧ ¬ QFClsPin.BlkD K T) ∨
      (∃ (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (m : ℕ) (S : Fin m → Finset (Fin L))
          (z z' : Fin m → Config L) (as : Fin m → CLEx L),
        f = .wseed c S0 z0 z0' m S z z' as ∧ ∃ k, ¬ QFClsPin.BlkD K (lEvalC (as k))) ∨
      (∃ (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (m : ℕ)
          (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L) (k : Fin m),
        f = .wgen c S0 z0 z0' a0 m S z z' as k ∧
          (¬ QFClsPin.BlkD K (lEvalC a0) ∨ ∃ k', k' ≠ k ∧ ¬ QFClsPin.BlkD K (lEvalC (as k')))) := by
  cases f with
  | un k S z z' =>
      cases k with
      | pinch => exact (h trivial).elim
      | offd => exact (h trivial).elim
      | conj T => exact Or.inl ⟨T, S, z, z', rfl, h⟩
      | note m => exact (h trivial).elim
      | shell σ c κ n cs => exact (h trivial).elim
  | wseed c S0 z0 z0' m S z z' as =>
      refine Or.inr (Or.inl ⟨c, S0, z0, z0', m, S, z, z', as, rfl, ?_⟩)
      by_contra hk
      push Not at hk
      exact h hk
  | wgen c S0 z0 z0' a0 m S z z' as k =>
      refine Or.inr (Or.inr ⟨c, S0, z0, z0', a0, m, S, z, z', as, k, rfl, ?_⟩)
      by_contra hk
      push Not at hk
      exact h hk
  | sprin _ _ _ _ _ _ _ _ _ _ _ _ => exact (h trivial).elim
  | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (h trivial).elim

/-- The two node shapes of `RowOriginStmt`. -/
def NodeAt (σ : SInfo L) (S0 : Finset (Fin L)) (z0 z0' : Config L) (N : CLEx L) : Prop :=
  (∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
      (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L),
      N = .shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) ∨
    (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (a : CLEx L),
      N = .un (.shell σ c κ n cs) S0 z0 z0' a)

theorem nodeAt_ne_opq {σ : SInfo L} {S0 : Finset (Fin L)} {z0 z0' : Config L} {N : CLEx L}
    (hN : NodeAt σ S0 z0 z0' N) (e : CEx L) : N ≠ .opq e := by
  rcases hN with ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp

/-- (Tr3 for both node shapes) A node whose labels agree on `K ⊆ S0` is block-diagonal on `K`. -/
theorem nodeAt_bd {σ : SInfo L} {S0 K : Finset (Fin L)} {z0 z0' : Config L} {N : CLEx L}
    (hN : NodeAt σ S0 z0 z0' N) (hK : K ⊆ S0) (hz : ∀ y ∈ K, z0 y = z0' y) :
    QFClsPin.BlkD K (lEvalC N) := by
  rcases hN with ⟨c, κ0, a0, n, nums, S, z, z', as, rfl⟩ | ⟨c, κ, n, cs, a, rfl⟩
  · exact QFClsTrP.shellBD L K σ c κ0 S0 z0 z0' a0 n nums S z z' as hK hz
  · exact QFClsTrP.uk_bd (k := .shell σ c κ n cs) trivial (QFClsPin.blkD_cmp hK hz _)

/-- (Tr4 for both node shapes) A node whose labels differ at `y ∈ K ∩ S0` is killed by `dph K`. -/
theorem nodeAt_kill {σ : SInfo L} {S0 K : Finset (Fin L)} {z0 z0' : Config L} {N : CLEx L}
    (hN : NodeAt σ S0 z0 z0' N) {y : Fin L} (hyK : y ∈ K) (hyS : y ∈ S0) (hy : z0 y ≠ z0' y) :
    QFClsPin.dph K (lEvalC N) = 0 := by
  rcases hN with ⟨c, κ0, a0, n, nums, S, z, z', as, rfl⟩ | ⟨c, κ, n, cs, a, rfl⟩
  · exact QFClsTrP.shellKill L K σ c κ0 S0 z0 z0' a0 n nums S z z' as y hyK hyS hy
  · exact QFClsTrP.uk_kill (k := .shell σ c κ n cs) trivial (QFClsPin.dph_cmp_eq_zero hyK hyS hy _)

theorem plugAll_ne_opq (fs : List (Frame L)) {N : CLEx L} (hN : ∀ e, N ≠ .opq e) (e : CEx L) :
    plugAll fs N ≠ .opq e := by
  cases fs with
  | nil => exact hN e
  | cons f fs => cases f <;> simp [plugAll, Frame.plug]

/-- **A frame path from a shell with opaque connectors** starts at its principal slot: either the path is empty
(the node is the shell itself) or the shell's principal is the path's remainder plugged with the node. -/
theorem root_path (fs : List (Frame L)) {N : CLEx L} (hN : ∀ e, N ≠ .opq e)
    {σ0 : SInfo L} {c0 : ℝ} {κ00 : Config L → Config L → ℝ} {S00 : Finset (Fin L)} {w0 w0' : Config L}
    {a0 : CLEx L} {n0 : ℕ} {nums0 : Fin n0 → NumD L} {S1 : Fin n0 → Finset (Fin L)}
    {y1 y1' : Fin n0 → Config L} {as0 : Fin n0 → CLEx L} (hop : ∀ k, ∃ e, as0 k = .opq e)
    (h : CLEx.shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0 = plugAll fs N) :
    (fs = [] ∧ N = .shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0) ∨
      ∃ fs' : List (Frame L), a0 = plugAll fs' N ∧ ∀ g ∈ fs', g ∈ fs := by
  cases fs with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons f fs' =>
      right
      cases f with
      | un _ _ _ _ => simp [plugAll, Frame.plug] at h
      | wseed _ _ _ _ _ _ _ _ _ => simp [plugAll, Frame.plug] at h
      | wgen _ _ _ _ _ _ _ _ _ _ _ => simp [plugAll, Frame.plug] at h
      | sprin _ _ _ _ _ _ _ _ _ _ _ _ =>
          simp only [plugAll, Frame.plug, CLEx.shell.injEq] at h
          exact ⟨fs', h.2.2.2.2.2.2.1, fun g hg => List.mem_cons_of_mem _ hg⟩
      | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
          exfalso
          simp only [plugAll, Frame.plug, CLEx.shell.injEq] at h
          obtain ⟨-, -, -, -, -, -, -, hn, -, -, -, -, has⟩ := h
          subst hn
          have has' := eq_of_heq has
          obtain ⟨e, he⟩ := hop k
          have h1 : as0 k = plugAll fs' N := by rw [has']; simp
          exact plugAll_ne_opq fs' hN e (h1.symm.trans he)

end Frames

/-! ## 2. Transport at the run's objects -/

section Run
variable {F : RuleFam} {γ : ℝ}

/-- **The root's shape**: every term of a capped shell is a shell node whose connectors are opaque. -/
theorem root_shape {cut : CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    ∃ (σ0 : SInfo L) (c0 : ℝ) (κ00 : Config L → Config L → ℝ) (S00 : Finset (Fin L)) (w0 w0' : Config L)
      (a0 : CLEx L) (n0 : ℕ) (nums0 : Fin n0 → NumD L) (S1 : Fin n0 → Finset (Fin L))
      (y1 y1' : Fin n0 → Config L) (as0 : Fin n0 → CLEx L),
      τ = .shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0 ∧ ∀ k, ∃ e, as0 k = .opq e := by
  unfold ltYCx texShellAtC rootC at hτ
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
  obtain ⟨w0, -, a0, -, f, hf, rfl⟩ := hτ
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, fun k => ?_⟩
  obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 (mem_choices_iff hf k)
  obtain ⟨a, ha, he'⟩ := List.mem_map.1 hw
  simp only [List.mem_singleton] at ha
  exact ⟨_, (congrArg Prod.snd he').symm.trans ha⟩

/-- **Transport at the run (consumer check of RowOrigin, Tr1–Tr6).** Every non-root tagged row `x` of a surviving
term `τ` of a capped shell is a row of a node `N` (labels `z0, z0'` on `S0`) reached from the root's principal by a
frame path `fs`, and for every site set `K`: (F2) if every frame is `FrameBD K` and the node is passive on
`K ⊆ S0`, the root is passive on `K ∩ S00`; (F1) if every frame is `FrameKill K`, the node is active at
`y ∈ K ∩ S0` and `K ⊆ S00`, the root is active at a site of `K`. -/
theorem transport_run {cut : CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    (hne : lEvalC τ ≠ 0) {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ)
    (hr : rootInfo τ ≠ some x.1) :
    ∃ (σ0 : SInfo L) (c0 : ℝ) (κ00 : Config L → Config L → ℝ) (S00 : Finset (Fin L)) (w0 w0' : Config L)
      (n0 : ℕ) (nums0 : Fin n0 → NumD L) (S1 : Fin n0 → Finset (Fin L)) (y1 y1' : Fin n0 → Config L)
      (as0 : Fin n0 → CLEx L) (fs : List (Frame L)) (N : CLEx L) (S0 : Finset (Fin L)) (z0 z0' : Config L),
      τ = .shell σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0 ∧
      NodeAt x.1 S0 z0 z0' N ∧
      x.2 ∈ mtrans (QPT2RL.actRow F γ L ω) (krows x.1 (plusRun F γ ω L) z0 z0') ∧
      (∀ K : Finset (Fin L), (∀ f ∈ fs, FrameBD K f) → K ⊆ S0 → (∀ y ∈ K, z0 y = z0' y) →
        ∀ y ∈ K, y ∈ S00 → w0 y = w0' y) ∧
      (∀ (K : Finset (Fin L)) (y : Fin L), (∀ f ∈ fs, FrameKill K f) → y ∈ K → y ∈ S0 →
        z0 y ≠ z0' y → K ⊆ S00 → ∃ y' ∈ K, w0 y' ≠ w0' y') := by
  have hx' : x ∈ (tagP (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ []).map Prod.snd := by
    rw [QRL6F.pfTagP_map_snd]; exact hx
  obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hx'
  obtain ⟨fs, hor⟩ := QFClsKxR.rowOrigin L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ [] r hr'
  obtain ⟨N, S0, z0, z0', hτN, hN, hrow⟩ : ∃ (N : CLEx L) (S0 : Finset (Fin L)) (z0 z0' : Config L),
      τ = plugAll fs N ∧ NodeAt r.2.1 S0 z0 z0' N ∧
        r.2.2 ∈ mtrans (QPT2RL.actRow F γ L ω) (krows r.2.1 (plusRun F γ ω L) z0 z0') := by
    rcases hor with ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, h1, h2⟩ |
      ⟨c, κ, n, cs, S0, z0, z0', a, h1, h2⟩
    · exact ⟨_, S0, z0, z0', h1, Or.inl ⟨c, κ0, a0, n, nums, S, z, z', as, rfl⟩, h2⟩
    · exact ⟨_, S0, z0, z0', h1, Or.inr ⟨c, κ, n, cs, a, rfl⟩, h2⟩
  obtain ⟨σ0, c0, κ00, S00, w0, w0', a0, n0, nums0, S1, y1, y1', as0, hτr, hop⟩ := root_shape hτ
  have hne' : lEvalC (.shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0) ≠ 0 := by
    rw [← hτr]; exact hne
  rcases root_path fs (nodeAt_ne_opq hN) hop (hτr.symm.trans hτN) with ⟨rfl, hNτ⟩ | ⟨fs', ha0, -⟩
  · exfalso
    rcases hN with ⟨c, κ0, b0, n, nums, S, z, z', as, rfl⟩ | ⟨c, κ, n, cs, a, rfl⟩
    · apply hr
      rw [hτN]
      rfl
    · cases hNτ
  · refine ⟨σ0, c0, κ00, S00, w0, w0', n0, nums0, S1, y1, y1', as0, fs', N, S0, z0, z0', ?_, hN, hrow,
      ?_, ?_⟩
    · rw [hτr, ha0]
    · intro K hK hKS hz y hyK hyS
      have hbd := QFClsTrP.bdTransport L K fs' N hK (nodeAt_bd hN hKS hz)
      rw [← ha0] at hbd
      exact QFClsTrP.rootPassive L K σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0 hne' hbd y hyK hyS
    · intro K y hK hyK hyS hy hKS
      have hk := QFClsTrP.killTransport L K fs' N hK (nodeAt_kill hN hyK hyS hy)
      rw [← ha0] at hk
      exact QFClsTrP.rootActive L K σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0 hne' hKS hk

/-- A root-active site projects into the projected root-active set. -/
theorem rootActP_of_site {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {σ0 : SInfo L} {c0 : ℝ} {κ00 : Config L → Config L → ℝ} {S00 : Finset (Fin L)} {w0 w0' : Config L}
    {a0 : CLEx L} {n0 : ℕ} {nums0 : Fin n0 → NumD L} {S1 : Fin n0 → Finset (Fin L)}
    {y1 y1' : Fin n0 → Config L} {as0 : Fin n0 → CLEx L} {y : Fin L} (hy : y ∈ S00) (hd : w0 y ≠ w0' y) :
    piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((y : ℕ) : ℤ) ∈
      rootActP F γ L ω j i (.shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0) := by
  simp only [rootActP, piS]
  refine Finset.mem_image.2 ⟨(y : ℕ), ?_, by simp⟩
  have hx' : ∃ a : Fin L, (a ∈ S00 ∧ w0 a ≠ w0' a) ∧ (a : ℕ) = (y : ℕ) := ⟨y, ⟨hy, hd⟩, rfl⟩
  simpa using hx'

end Run

/-! ## 3. B0′ and `RootActIn` at the consumer (`F3g`) -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`RootActIn` at the consumer**: a root-active site of a surviving term projects into `rootActP ∩ projRoot`
(the memberships `p ∈ rootActP`, `p ∈ projRoot` of `TailOrGroup15`'s tails). -/
theorem rootAct_point_F3g (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L} (hτ : τ ∈ ltYCx (F3g Crec P q) γ cut L ω j i t)
    (hne : lEvalC τ ≠ 0) {σ0 : SInfo L} {c0 : ℝ} {κ00 : Config L → Config L → ℝ} {S00 : Finset (Fin L)}
    {w0 w0' : Config L} {a0 : CLEx L} {n0 : ℕ} {nums0 : Fin n0 → NumD L} {S1 : Fin n0 → Finset (Fin L)}
    {y1 y1' : Fin n0 → Config L} {as0 : Fin n0 → CLEx L}
    (hτs : τ = .shell σ0 c0 κ00 S00 w0 w0' a0 n0 nums0 S1 y1 y1' as0) {y : Fin L} (hy : y ∈ S00)
    (hd : w0 y ≠ w0' y) :
    piS (QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j)) (repF (F3g Crec P q) γ L ω j i) ((y : ℕ) : ℤ) ∈
        rootActP (F3g Crec P q) γ L ω j i τ ∧
      piS (QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j)) (repF (F3g Crec P q) γ L ω j i) ((y : ℕ) : ℤ) ∈
        projRoot (F3g Crec P q) γ L ω j i := by
  have h1 : piS (QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j)) (repF (F3g Crec P q) γ L ω j i)
      ((y : ℕ) : ℤ) ∈ rootActP (F3g Crec P q) γ L ω j i τ := by
    rw [hτs]; exact rootActP_of_site hy hd
  exact ⟨h1, QFClsRA.rootActIn_F3g P q hγ cut L ω j i t hf τ hτ hne h1⟩

/-- **B0′ at the consumer**: in `TailOrGroup15`'s context at `F3g`, `cutYO (2/3)`, `zsQ₀` (a surviving term, a
qualifying entry, an occurrence `q` and a thin row `h` of its node), the row has an active site, and
`QFClsAudit1.side_F3g` gives the two principal cells, the active ends and the side of length `≥ s·grade/15`. -/
theorem side_F3g_B0 {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    (hne0 : lEvalC τ ≠ 0)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
    (hr : rootInfo τ ≠ some x.1) (hz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1) (hg : 144 < x.1.grade)
    {q : List ℕ} (hq : ShO (QPBXTCLink.rootE (F3g Crec P QUConst.qStar) γ L ω j i) [] q x.1)
    {h : KRow} (hh : h ∈ rowsAt (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) x.1)
    (hthin : ThinRow (1 / 12) x.1.grade h)
    (hfoot : ∀ y, FootN x.1 y → y < (L : ℤ)) :
    ∃ hne : (act h).Nonempty,
    ∃ a ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
    ∃ b ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
      projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i ∧
      projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
        (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne)) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
        (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne)) ∧
      piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne) ≤
        piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne) ∧
      ((x.1.grade : ℝ) * ((F3g Crec P QUConst.qStar).P γ).s ≤
          15 * ((piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne) -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a : ℕ) : ℝ) ∨
        (x.1.grade : ℝ) * ((F3g Crec P QUConst.qStar).P γ).s ≤
          15 * ((projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne) : ℕ) : ℝ)) := by
  have hne := QFClsB0.act_nonempty_of_rowsAt (Crec := Crec) P QUConst.qStar hγ
    (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne0 x hx h hh
  exact ⟨hne, QFClsAudit1.side_F3g P hγ hf hτ hx hr hz hg hq hh hthin hne hfoot⟩

end F3g

end QFClsAudit2

import imbrie.QFClsPin
import imbrie.QFClsTrS
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXWO

/-! # QFClsTrP · proofs of the transport layer `Tr1`-`Tr6` (cls, round 2, worker `cls-r2-trp`)

New file. Per-frame lemmas `bd_plug`, `kill_plug`, then induction on the list of frames; the shell/root leaves
from `blkD_cmp`, `dph_cmp_eq_zero`, `cmp_eq_zero_of_dph`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXW QPBXT QPBXTC QFClsPin QFClsTrS

namespace QFClsTrP

variable {L : ℕ}

/-! ## Small algebra -/

theorem blkD_cmp_of {K S : Finset (Fin L)} {z z' : Config L} {X : Op L} (hX : BlkD K X) :
    BlkD K (cmp S z z' X) :=
  blkD_mul (blkD_mul (blkD_proj K S z) hX) (blkD_proj K S z')

theorem dph_cmp_zero_of {K S : Finset (Fin L)} {z z' : Config L} {X : Op L} (hX : dph K X = 0) :
    dph K (cmp S z z' X) = 0 := by
  unfold QPBXW.cmp
  rw [dph_mul_right (blkD_proj K S z') (proj S z * X), dph_mul_left (blkD_proj K S z) X, hX]
  simp

theorem blkD_sub {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A) (hB : BlkD K B) :
    BlkD K (A - B) := by
  rw [blkD_iff_dph] at hA hB ⊢
  rw [dph_sub, hA, hB]

theorem blkD_star {K : Finset (Fin L)} {T : Op L} (hT : BlkD K T) : BlkD K (star T) := by
  rw [blkD_iff_dph] at hT ⊢
  rw [Matrix.star_eq_conjTranspose, dph_conjTranspose, hT]

theorem pinch_eq_zero_of_dph {K : Finset (Fin L)} {X : Op L} (hX : dph K X = 0) :
    PX.pinch X = 0 := by
  ext u v
  have h := congrFun (congrFun hX u) u
  rw [dph_apply] at h
  simp only [PX.pinch, Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with huv
  · subst huv
    simpa using h
  · rfl

theorem shellHom_zero_op (c : ℝ) (κ : Config L → Config L → ℝ) :
    QPBXMono.shellHom c κ (0 : Op L) = 0 := map_zero _

theorem shellHom_zero_ker (c : ℝ) (X : Op L) :
    QPBXMono.shellHom c (0 : Config L → Config L → ℝ) X = 0 := by
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  have : (Matrix.of fun u v => (((0 : Config L → Config L → ℝ) u v : ℝ) : ℂ) * X u v) = (0 : Op L) := by
    ext u v; simp
  rw [this]
  unfold PX.antisym
  simp

theorem blkD_shellHom {K : Finset (Fin L)} (c : ℝ) (κ : Config L → Config L → ℝ) {X : Op L}
    (hX : BlkD K X) : BlkD K (QPBXMono.shellHom c κ X) := by
  rw [blkD_iff_dph] at hX ⊢
  rw [dph_shellHom, hX]

theorem dph_shellHom_zero {K : Finset (Fin L)} (c : ℝ) (κ : Config L → Config L → ℝ) {X : Op L}
    (hX : dph K X = 0) : dph K (QPBXMono.shellHom c κ X) = 0 := by
  rw [dph_shellHom, hX, shellHom_zero_op]

/-! ## Unary kinds -/

theorem uk_bd {K : Finset (Fin L)} {k : UKind L} (hk : UkOK K k) {X : Op L} (hX : BlkD K X) :
    BlkD K (k.op X) := by
  cases k with
  | pinch => exact blkD_diagonal K _
  | offd =>
      show BlkD K (X - PX.pinch X)
      exact blkD_sub hX (blkD_diagonal K _)
  | conj T =>
      show BlkD K (T * X * star T)
      exact blkD_mul (blkD_mul hk hX) (blkD_star hk)
  | note m => exact hX
  | shell σ c κ n conns =>
      exact blkD_shellHom c (fun u v => κ u v) hX

theorem uk_kill {K : Finset (Fin L)} {k : UKind L} (hk : UkOK K k) {X : Op L} (hX : dph K X = 0) :
    dph K (k.op X) = 0 := by
  cases k with
  | pinch =>
      show dph K (PX.pinch X) = 0
      rw [pinch_eq_zero_of_dph hX]; exact dph_zero K
  | offd =>
      show dph K (X - PX.pinch X) = 0
      rw [pinch_eq_zero_of_dph hX, sub_zero]; exact hX
  | conj T =>
      show dph K (T * X * star T) = 0
      rw [dph_mul_right (blkD_star hk), dph_mul_left hk, hX]
      simp
  | note m => exact hX
  | shell σ c κ n conns =>
      exact dph_shellHom_zero c (fun u v => κ u v) hX

/-! ## The fold `G` -/

theorem G_succ' {m : ℕ} (x : Op L) (φ : Fin (m + 1) → Op L) :
    QPBXMono.G x φ = QPBXMono.G (PX.comm (φ 0) x) (fun k => φ k.succ) := by
  simp [QPBXMono.G, List.ofFn_succ]

theorem G_bd {K : Finset (Fin L)} {m : ℕ} {φ : Fin m → Op L} (hφ : ∀ k, BlkD K (φ k)) {x : Op L}
    (hx : BlkD K x) : BlkD K (QPBXMono.G x φ) := by
  rw [blkD_iff_dph] at hx ⊢
  rw [dph_G hφ, hx]

theorem G_kill_at {K : Finset (Fin L)} :
    ∀ {m : ℕ} (x : Op L) (φ : Fin m → Op L) (k : Fin m), BlkD K x → dph K (φ k) = 0 →
      (∀ k', k' ≠ k → BlkD K (φ k')) → dph K (QPBXMono.G x φ) = 0
  | 0, _, _, k, _, _, _ => k.elim0
  | m + 1, x, φ, k, hx, hk, hothers => by
      rw [G_succ']
      induction k using Fin.cases with
      | zero =>
          have h1 : dph K (PX.comm (φ 0) x) = 0 := by
            unfold PX.comm
            rw [dph_sub, dph_mul_right hx, dph_mul_left hx, hk]
            simp
          exact dph_G_eq_zero (fun j => hothers j.succ (Fin.succ_ne_zero j)) h1
      | succ j =>
          have h0 : BlkD K (φ 0) := hothers 0 (Fin.succ_ne_zero j).symm
          have h1 : BlkD K (PX.comm (φ 0) x) := blkD_sub (blkD_mul h0 hx) (blkD_mul hx h0)
          refine G_kill_at (PX.comm (φ 0) x) (fun k => φ k.succ) j h1 hk ?_
          intro k' hk'
          exact hothers k'.succ (fun h => hk' (Fin.succ_injective _ h))

/-! ## Per-frame transport -/

theorem bd_plug {K : Finset (Fin L)} {f : Frame L} (hf : FrameBD K f) {a : CLEx L}
    (ha : BlkD K (CLEx.lEvalC a)) : BlkD K (CLEx.lEvalC (f.plug a)) := by
  cases f with
  | un k S z z' =>
      exact uk_bd hf (blkD_cmp_of ha)
  | wseed c S0 z0 z0' m S z z' as =>
      show BlkD K (((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (CLEx.lEvalC a))
        (fun k => cmp (S k) (z k) (z' k) (CLEx.lEvalC (as k))))
      exact blkD_smul _ (G_bd (fun k => blkD_cmp_of (hf k)) (blkD_cmp_of ha))
  | wgen c S0 z0 z0' a0 m S z z' as k =>
      show BlkD K (((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (CLEx.lEvalC a0))
        (fun k' => cmp (S k') (z k') (z' k') (CLEx.lEvalC (Function.update as k a k'))))
      refine blkD_smul _ (G_bd (fun k' => blkD_cmp_of ?_) (blkD_cmp_of hf.1))
      by_cases h : k' = k
      · subst h; simpa using ha
      · rw [Function.update_of_ne h]; exact hf.2 k' h
  | sprin σ c κ0 S0 z0 z0' n nums S z z' as =>
      exact blkD_shellHom _ _ (blkD_cmp_of ha)
  | sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k =>
      exact blkD_shellHom _ _ (blkD_cmp_of hf)

theorem kill_plug {K : Finset (Fin L)} {f : Frame L} (hf : FrameKill K f) {a : CLEx L}
    (ha : dph K (CLEx.lEvalC a) = 0) : dph K (CLEx.lEvalC (f.plug a)) = 0 := by
  cases f with
  | un k S z z' =>
      exact uk_kill hf (dph_cmp_zero_of ha)
  | wseed c S0 z0 z0' m S z z' as =>
      show dph K (((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (CLEx.lEvalC a))
        (fun k => cmp (S k) (z k) (z' k) (CLEx.lEvalC (as k)))) = 0
      rw [dph_smul, dph_G_eq_zero (fun k => blkD_cmp_of (hf k)) (dph_cmp_zero_of ha), smul_zero]
  | wgen c S0 z0 z0' a0 m S z z' as k =>
      show dph K (((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (CLEx.lEvalC a0))
        (fun k' => cmp (S k') (z k') (z' k') (CLEx.lEvalC (Function.update as k a k')))) = 0
      rw [dph_smul]
      have : dph K (QPBXMono.G (cmp S0 z0 z0' (CLEx.lEvalC a0))
        (fun k' => cmp (S k') (z k') (z' k') (CLEx.lEvalC (Function.update as k a k')))) = 0 := by
        refine G_kill_at _ _ k (blkD_cmp_of hf.1) ?_ ?_
        · simpa using dph_cmp_zero_of ha
        · intro k' hk'
          rw [Function.update_of_ne hk']
          exact blkD_cmp_of (hf.2 k' hk')
      rw [this, smul_zero]
  | sprin σ c κ0 S0 z0 z0' n nums S z z' as =>
      exact dph_shellHom_zero _ _ (dph_cmp_zero_of ha)
  | sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k =>
      -- the killed connector has zero diagonal, hence zero numerator
      have hd : dph K (cmp (S k) (z k) (z' k) (CLEx.lEvalC a)) = 0 := dph_cmp_zero_of ha
      have hdiag : ∀ w : Config L, cmp (S k) (z k) (z' k) (CLEx.lEvalC a) w w = 0 := by
        intro w
        have h := congrFun (congrFun hd w) w
        rw [dph_apply] at h
        simpa using h
      have hnum : numF (nums k) (cmp (S k) (z k) (z' k) (CLEx.lEvalC a)) = 0 := by
        funext u v
        simp [numF, numV, hdiag]
      have hker : (κ0 * ∏ k', numF (nums k') (cmp (S k') (z k') (z' k')
          (CLEx.lEvalC (Function.update as k a k')))) = 0 := by
        have hp : (∏ k', numF (nums k') (cmp (S k') (z k') (z' k')
            (CLEx.lEvalC (Function.update as k a k')))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          simpa using hnum
        rw [hp, mul_zero]
      show dph K (QPBXMono.shellHom c (κ0 * ∏ k', numF (nums k') (cmp (S k') (z k') (z' k')
          (CLEx.lEvalC (Function.update as k a k')))) (cmp S0 z0 z0' (CLEx.lEvalC a0))) = 0
      rw [hker, shellHom_zero_ker, dph_zero]

/-! ## The six statements -/

theorem bdTransport : QFClsTrS.BDTransportStmt := by
  intro L K fs a hfs ha
  induction fs with
  | nil => exact ha
  | cons f fs ih =>
      exact bd_plug (hfs f (List.mem_cons_self ..))
        (ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)))

theorem killTransport : QFClsTrS.KillTransportStmt := by
  intro L K fs a hfs ha
  induction fs with
  | nil => exact ha
  | cons f fs ih =>
      exact kill_plug (hfs f (List.mem_cons_self ..))
        (ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)))

theorem shellBD : QFClsTrS.ShellBDStmt := by
  intro L K σ c κ0 S0 z0 z0' a0 n nums S z z' as hK hz
  exact blkD_shellHom _ _ (blkD_cmp hK hz _)

theorem shellKill : QFClsTrS.ShellKillStmt := by
  intro L K σ c κ0 S0 z0 z0' a0 n nums S z z' as y hyK hyS hne
  exact dph_shellHom_zero _ _ (dph_cmp_eq_zero hyK hyS hne _)

theorem rootPassive : QFClsTrS.RootPassiveStmt := by
  intro L K σ c κ0 S0 z0 z0' a0 n nums S z z' as hne hBD y hyK hyS
  by_contra hyne
  apply hne
  have h0 : cmp S0 z0 z0' (CLEx.lEvalC a0) = 0 := by
    ext u v
    rw [QPBXBlk.cmp_apply]
    by_cases h1 : Agree S0 z0 u
    · by_cases h2 : Agree S0 z0' v
      · have hn : ¬ ∀ x ∈ K, u x = v x := by
          intro h
          apply hyne
          rw [← h1 y hyS, ← h2 y hyS, h y hyK]
        rw [(blkD_iff_entries K _).1 hBD u v hn]
        simp
      · simp [h2]
    · simp [h1]
  show QPBXMono.shellHom c _ (cmp S0 z0 z0' (CLEx.lEvalC a0)) = 0
  rw [h0, shellHom_zero_op]

theorem rootActive : QFClsTrS.RootActiveStmt := by
  intro L K σ c κ0 S0 z0 z0' a0 n nums S z z' as hne hK hd
  by_contra hcon
  push Not at hcon
  apply hne
  have h0 : cmp S0 z0 z0' (CLEx.lEvalC a0) = 0 := cmp_eq_zero_of_dph hK hcon hd
  show QPBXMono.shellHom c _ (cmp S0 z0 z0' (CLEx.lEvalC a0)) = 0
  rw [h0, shellHom_zero_op]

end QFClsTrP

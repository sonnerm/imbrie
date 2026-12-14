import imbrie.QFClsKx
import imbrie.QFClsR3S

/-! # QFClsKw · proofs of `GSuppStmt`, `WordSeedKillStmt`, `WordGenKillStmt`, `SSubIvStmt`, and
`ivOf σ.S ∈ σ.wins` for `sinfo` (cls, round 3, worker `cls-r3-kw`)

New file. Induction on the word length with the head step `G x φ = G (comm (φ 0) x) (φ ∘ succ)`; the far-end step
is `QFClsKx.killExt`; the tail of block-diagonal generators is `QFClsPin.dph_G_eq_zero`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QFClsPin

namespace QFClsKw

variable {L : ℕ}

theorem G_succ {m : ℕ} (x : Op L) (φ : Fin (m + 1) → Op L) :
    QPBXMono.G x φ = QPBXMono.G (PX.comm (φ 0) x) (fun k => φ k.succ) := by
  simp [QPBXMono.G, List.ofFn_succ]

theorem supp_comm {S T : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn S A)
    (hB : MFI.SupportedOn T B) : MFI.SupportedOn (S ∪ T) (PX.comm A B) := by
  intro j hj Q
  have hjS : j ∉ S := fun h => hj (Finset.mem_union_left _ h)
  have hjT : j ∉ T := fun h => hj (Finset.mem_union_right _ h)
  unfold PX.comm
  exact ((hA j hjS Q).mul_right (hB j hjT Q)).sub_right ((hB j hjT Q).mul_right (hA j hjS Q))

theorem supp_mono {S T : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (hST : S ⊆ T) :
    MFI.SupportedOn T A := fun j hj Q => h j (fun hS => hj (hST hS)) Q

theorem supp_comm_same {W : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn W A)
    (hB : MFI.SupportedOn W B) : MFI.SupportedOn W (PX.comm A B) := by
  have := supp_comm hA hB
  rwa [Finset.union_self] at this

theorem comm_neg_swap (A B : Op L) : PX.comm A B = -PX.comm B A := by
  unfold PX.comm; rw [neg_sub]

theorem dph_neg' (K : Finset (Fin L)) (X : Op L) : dph K (-X) = -dph K X := by
  have h := dph_sub K 0 X
  rw [dph_zero] at h
  simpa using h

theorem blkD_comm {K : Finset (Fin L)} {A B : Op L} (hA : BlkD K A) (hB : BlkD K B) :
    BlkD K (PX.comm A B) := by
  intro c
  unfold PX.comm
  exact ((blkD_mul hA hB c).sub_right (blkD_mul hB hA c))

/-! ## (a) -/

theorem gSupp_aux : ∀ {m : ℕ} (W : Finset (Fin L)) (x : Op L) (φ : Fin m → Op L),
    MFI.SupportedOn W x → (∀ k, MFI.SupportedOn W (φ k)) → MFI.SupportedOn W (QPBXMono.G x φ)
  | 0, _, x, φ, hx, _ => by simpa [QPBXMono.G] using hx
  | m + 1, W, x, φ, hx, hφ => by
      rw [G_succ]
      exact gSupp_aux W _ _ (supp_comm_same (hφ 0) hx) (fun k => hφ k.succ)

theorem gSupp : QFClsR3S.GSuppStmt := by
  intro L W m x φ hx hφ
  exact gSupp_aux W x φ hx hφ

/-! ## (b) -/

theorem wordSeedKill_aux : ∀ {m : ℕ} (K WA WB : Finset (Fin L)) (x : Op L) (φ : Fin m → Op L) (m0 : Fin m),
    BlkD K x → MFI.SupportedOn (WA ∪ K) x →
    (∀ k : Fin m, k < m0 → BlkD K (φ k) ∧ MFI.SupportedOn (WA ∪ K) (φ k)) →
    MFI.SupportedOn (WB ∪ K) (φ m0) → Disjoint WA WB →
    (∀ k : Fin m, m0 < k → BlkD K (φ k)) →
      dph K (QPBXMono.G x φ) = 0
  | 0, _, _, _, _, _, m0, _, _, _, _, _, _ => m0.elim0
  | m + 1, K, WA, WB, x, φ, m0, hBx, hSx, hlt, hSm, hdis, hgt => by
      rw [G_succ]
      induction m0 using Fin.cases with
      | zero =>
          have h1 : dph K (PX.comm (φ 0) x) = 0 := by
            rw [comm_neg_swap, dph_neg', QFClsKx.killExt L K WA WB x (φ 0) hBx hSx hSm hdis, neg_zero]
          exact dph_G_eq_zero (fun j => hgt j.succ (Fin.succ_pos j)) h1
      | succ j =>
          have h0 := hlt 0 (Fin.succ_pos j)
          have hB' : BlkD K (PX.comm (φ 0) x) := blkD_comm h0.1 hBx
          have hS' : MFI.SupportedOn (WA ∪ K) (PX.comm (φ 0) x) :=
            supp_comm_same h0.2 hSx
          refine wordSeedKill_aux K WA WB _ (fun k => φ k.succ) j hB' hS' ?_ hSm hdis ?_
          · intro k hk
            exact hlt k.succ (Fin.succ_lt_succ_iff.mpr hk)
          · intro k hk
            exact hgt k.succ (Fin.succ_lt_succ_iff.mpr hk)

theorem wordSeedKill : QFClsR3S.WordSeedKillStmt := by
  intro L K WA WB m x φ m0 hBx hSx hlt hSm hdis hgt
  exact wordSeedKill_aux K WA WB x φ m0 hBx hSx hlt hSm hdis hgt

/-! ## (c) -/

theorem wordGenKill_aux : ∀ {m : ℕ} (K WA WB : Finset (Fin L)) (x : Op L) (φ : Fin m → Op L) (k0 : Fin m),
    BlkD K (φ k0) → MFI.SupportedOn (WA ∪ K) (φ k0) →
    MFI.SupportedOn (WB ∪ K) x → (∀ k : Fin m, k < k0 → MFI.SupportedOn (WB ∪ K) (φ k)) → Disjoint WA WB →
    (∀ k : Fin m, k0 < k → BlkD K (φ k)) →
      dph K (QPBXMono.G x φ) = 0
  | 0, _, _, _, _, _, k0, _, _, _, _, _, _ => k0.elim0
  | m + 1, K, WA, WB, x, φ, k0, hBk, hSk, hSx, hlt, hdis, hgt => by
      rw [G_succ]
      induction k0 using Fin.cases with
      | zero =>
          have h1 : dph K (PX.comm (φ 0) x) = 0 :=
            QFClsKx.killExt L K WA WB (φ 0) x hBk hSk hSx hdis
          exact dph_G_eq_zero (fun j => hgt j.succ (Fin.succ_pos j)) h1
      | succ j =>
          have h0 := hlt 0 (Fin.succ_pos j)
          have hS' : MFI.SupportedOn (WB ∪ K) (PX.comm (φ 0) x) :=
            supp_comm_same h0 hSx
          refine wordGenKill_aux K WA WB _ (fun k => φ k.succ) j hBk hSk hS' ?_ hdis ?_
          · intro k hk
            exact hlt k.succ (Fin.succ_lt_succ_iff.mpr hk)
          · intro k hk
            exact hgt k.succ (Fin.succ_lt_succ_iff.mpr hk)

theorem wordGenKill : QFClsR3S.WordGenKillStmt := by
  intro L K WA WB m x φ k0 hBk hSk hSx hlt hdis hgt
  exact wordGenKill_aux K WA WB x φ k0 hBk hSk hSx hlt hdis hgt

/-! ## (d) -/

theorem sSubIv : QFClsR3S.SSubIvStmt := by
  intro L Q σ iv pr cs hGC hmem s hs
  obtain ⟨hint, _, _, hwin⟩ := hGC
  obtain ⟨a, ha, b, hb, hal, hhb⟩ := hwin _ hmem
  have hne : σ.S.Nonempty := ⟨s, hs⟩
  have hI : QPBXT.ivOf σ.S = ⟨((σ.S.min' hne : Fin L) : ℕ), ((σ.S.max' hne : Fin L) : ℕ), by
      exact_mod_cast Fin.le_def.mp (Finset.min'_le_max' σ.S hne)⟩ := by
    simp [QPBXT.ivOf, hne]
  rw [hI] at hal hhb
  have h1 : (σ.S.min' hne : ℕ) ≤ (s : ℕ) := Fin.le_def.mp (Finset.min'_le σ.S s hs)
  have h2 : (s : ℕ) ≤ (σ.S.max' hne : ℕ) := Fin.le_def.mp (Finset.le_max' σ.S s hs)
  have h3 : a ≤ (s : ℕ) := by
    have : (a : ℤ) ≤ ((σ.S.min' hne : Fin L) : ℕ) := hal
    omega
  have h4 : (s : ℕ) ≤ b := by
    have : (((σ.S.max' hne : Fin L) : ℕ) : ℤ) ≤ b := hhb
    omega
  exact hint a ha b hb s h3 h4

/-! ## (e) -/

theorem depths_dl_dr {ι : Type} (t : ShellIx ι) :
    (QLWin.dl t, QLWin.dr t) ∈ QPBXT.depths t := by
  cases t <;> simp [QLWin.dl, QLWin.dr, QPBXT.depths]

theorem ivOf_S_mem_wins (P : Params) (j : ℕ) {L : ℕ} (Y : GState L) (i : Y.st.ord.idx)
    (t : ShellIx Y.st.aIdx) :
    QPBXT.ivOf (QPBXT.sinfo P j Y i t).S ∈ (QPBXT.sinfo P j Y i t).wins := by
  unfold QPBXT.sinfo
  refine List.mem_map.mpr ?_
  exact ⟨(QLWin.dl t, QLWin.dr t), depths_dl_dr t, rfl⟩

end QFClsKw

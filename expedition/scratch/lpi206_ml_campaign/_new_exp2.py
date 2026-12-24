def exp2_pair(recA, recB, cacheA, cacheB, tag):
    """Align two independently trained models on the same prompt corpus.

    All Procrustes/chirality operators run on unit-Frobenius-normalized
    top-k PCA projections (cross-model activation scales differ by up to
    ~100x, which confounds raw residuals; det(Q) is invariant to positive
    scaling so chirality signs are unaffected). Canonical correlations are
    computed inside the k-dim subspace (full-space CCA with n=64 << d is
    degenerate) with a matched row-permutation null."""
    MA, MB = recA["mean"], recB["mean"]
    n = MA.shape[0]
    check(MB.shape[0] == n, "pair prompt count mismatch")
    SA, SB = MA.shape[1], MB.shape[1]
    rng = rng_for(("e2", tag))
    grid = [j / (GRID_DEPTHS - 1) for j in range(GRID_DEPTHS)]
    # k-independent per-grid quantities (full-state linear CKA)
    shared = []
    for g in grid:
        lA = int(round(g * (SA - 1)))
        lB = int(round(g * (SB - 1)))
        shared.append({
            "grid_depth": g, "layer_a": lA, "layer_b": lB,
            "cka_full": linear_cka(MA[:, lA, :], MB[:, lB, :]),
        })
    per_k = {}
    for k in K_LIST:
        rows = []
        for sh in shared:
            g, lA, lB = sh["grid_depth"], sh["layer_a"], sh["layer_b"]
            X = MA[:, lA, :]
            Y = MB[:, lB, :]
            Xc, Yc = center_rows(X), center_rows(Y)
            VA = cacheA[lA][:, :k]
            VB = cacheB[lB][:, :k]
            check(VA.shape[1] == k and VB.shape[1] == k,
                  f"PCA cache narrower than k={k}")
            Xp, Yp = Xc @ VA, Yc @ VB
            nx = float(np.linalg.norm(Xp))
            ny = float(np.linalg.norm(Yp))
            check(nx > 0 and ny > 0, "zero-norm PCA projection")
            Xn, Yn = Xp / nx, Yp / ny      # unit Frobenius (shape only)
            M = (Xn.T @ Yn) / n
            sM, detM = sign_det(M)
            svM = np.linalg.svd(M, compute_uv=False)
            sv_min_ratio = float(svM[-1] / max(svM[0], 1e-300))
            Q, res_O = procrustes_O(Xn, Yn)
            sQ, _ = sign_det(Q)
            _Qso, res_SO = procrustes_SO(Xn, Yn)
            _Qraw, res_O_raw = procrustes_O(Xp, Yp)  # scale-confounded diagnostic
            cka_full = sh["cka_full"]
            cka_k = linear_cka(Xn, Yn)
            # subspace canonical correlations + matched row-permutation null
            canon = canonical_correlations(Xn, Yn, k_report=min(8, k))
            canon_null_top1 = []
            for _ in range(N_CANON_NULL):
                Yperm = Yn[rng.permutation(n)]
                cn = canonical_correlations(Xn, Yperm, k_report=1)
                canon_null_top1.append(cn[0])
            p_canon_top1 = perm_null_p_one_sided(canon[0], canon_null_top1)
            # nulls
            perm_signs = []
            perm_res = []
            for _ in range(N_E2_PERM):
                Yperm = Yn[rng.permutation(n)]
                s_p, _ = sign_det((Xn.T @ Yperm) / n)
                _Qp, res_p = procrustes_O(Xn, Yperm)
                perm_signs.append(s_p)
                perm_res.append(res_p)
            Qr = random_orthogonal(k, rng)
            Yrot = Yn @ Qr.T
            cka_rot = linear_cka(Xn, Yrot)
            detQr = float(np.linalg.det(Qr))
            R = np.eye(k)
            R[0, 0] = -1.0
            Yrefl = Yn @ R.T
            s_refl, _ = sign_det((Xn.T @ Yrefl) / n)
            cka_refl = linear_cka(Xn, Yrefl)
            rows.append({
                "grid_depth": g, "layer_a": lA, "layer_b": lB,
                "chirality_sign_detM": int(sM),
                "log10_abs_detM": float(math.log10(abs(detM))) if detM != 0 else None,
                "chirality_sv_min_ratio": sv_min_ratio,
                "procrustes_sign_detQ": int(sQ),
                "res_O": res_O, "res_SO": res_SO,
                "res_SO_minus_res_O": res_SO - res_O,
                "res_O_raw_scale_confounded": res_O_raw,
                "fro_norm_ratio_a_over_b": nx / ny,
                "cka_full": cka_full, "cka_k": cka_k,
                "canon_top1": canon[0],
                "canon_top1_null_mean": float(np.mean(canon_null_top1)),
                "canon_top1_empirical_p": p_canon_top1,
                "canon_top_min8": [float(x) for x in canon],
                "null_perm_signs": [int(x) for x in perm_signs],
                "null_perm_res_O_mean": float(np.mean(perm_res)),
                "null_rot_cka_k": cka_rot,
                "null_rot_detQ": detQr,
                "cka_blindspot_abs_diff": abs(cka_rot - cka_k),
                "null_refl_sign": int(s_refl),
                "null_refl_cka_k": cka_refl,
                "refl_detected": int(s_refl == -sM and abs(cka_refl - cka_k) < 1e-9),
            })
        signs = np.array([r["chirality_sign_detM"] for r in rows])
        detq = np.array([r["procrustes_sign_detQ"] for r in rows])
        resO = np.array([r["res_O"] for r in rows])
        resSO = np.array([r["res_SO"] for r in rows])
        ckaF = np.array([r["cka_full"] for r in rows])
        ckaK = np.array([r["cka_k"] for r in rows])
        svr = np.array([r["chirality_sv_min_ratio"] for r in rows])
        canon1 = np.array([r["canon_top1"] for r in rows])
        canon1p = np.array([r["canon_top1_empirical_p"] for r in rows])
        neg = detq < 0
        pos = detq > 0
        # sign-flip count along depth + matched row-permutation null
        def flip_count(seq):
            return int(np.sum(seq[1:] != seq[:-1]))
        obs_flips = flip_count(detq)
        null_flips = []
        for _ in range(200):
            seq = []
            for r in rows:
                ps = r["null_perm_signs"]
                seq.append(ps[rng.integers(0, len(ps))])
            null_flips.append(flip_count(np.array(seq)))
        null_flips = np.array(null_flips)
        p_flips = (1.0 + float(np.sum(null_flips <= obs_flips))) / (1.0 + len(null_flips))
        per_k[str(k)] = {
            "rows": rows,
            "summary": {
                "k": k,
                "n_grid_points": len(rows),
                "n_detQ_negative": int(neg.sum()),
                "n_detM_negative": int((signs < 0).sum()),
                "n_degenerate": int((signs == 0).sum()),
                "sign_consistency_detM_vs_detQ": float(np.mean(signs == detq)),
                "mean_res_O": float(resO.mean()),
                "mean_res_SO": float(resSO.mean()),
                "mean_res_O_raw_scale_confounded": float(np.mean(
                    [r["res_O_raw_scale_confounded"] for r in rows])),
                "mean_fro_norm_ratio_a_over_b": float(np.mean(
                    [r["fro_norm_ratio_a_over_b"] for r in rows])),
                "mean_res_SO_minus_res_O_at_detQ_neg":
                    float((resSO[neg] - resO[neg]).mean()) if neg.any() else None,
                "mean_res_SO_minus_res_O_at_detQ_pos":
                    float((resSO[pos] - resO[pos]).mean()) if pos.any() else None,
                "mean_cka_full_at_detQ_neg": float(ckaF[neg].mean()) if neg.any() else None,
                "mean_cka_full_at_detQ_pos": float(ckaF[pos].mean()) if pos.any() else None,
                "mean_cka_full": float(ckaF.mean()),
                "min_cka_full": float(ckaF.min()),
                "mean_cka_k": float(ckaK.mean()),
                "mean_chirality_sv_min_ratio": float(svr.mean()),
                "n_rows_chirality_identifiable_sv_ratio_gt_1e-3":
                    int(np.sum(svr > 1e-3)),
                "mean_canon_top1": float(canon1.mean()),
                "mean_canon_top1_null": float(np.mean(
                    [r["canon_top1_null_mean"] for r in rows])),
                "n_rows_canon_top1_p_lt_0.05": int(np.sum(canon1p < 0.05)),
                "sign_flip_count_along_depth": obs_flips,
                "null_flip_count_mean": float(null_flips.mean()),
                "null_flip_count_p05": float(np.quantile(null_flips, 0.05)),
                "flip_count_empirical_p_lower": p_flips,
                "null_perm_reflection_rate": float(np.mean(
                    [s < 0 for r in rows for s in r["null_perm_signs"]])),
                "cka_blindspot_max_abs_diff": float(max(
                    r["cka_blindspot_abs_diff"] for r in rows)),
                "injected_reflection_detection_rate": float(np.mean(
                    [r["refl_detected"] for r in rows])),
                "detQ_sign_sequence": [int(x) for x in detq],
            },
        }
    return per_k

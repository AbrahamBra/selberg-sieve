# Controle numerique : J(z)V(z) -> e^{-k gamma}/Gamma(k+1) pour g(p)=k/p (p>2k), et loi de Y.
import numpy as np, math, sys
def JV(z, k):
    N = z
    spf = np.zeros(N+1, dtype=np.int64)
    for p in range(2, N+1):
        if spf[p] == 0:
            spf[p::p][spf[p::p] == 0] = p
    h = np.zeros(N+1); h[1] = 1.0
    for n in range(2, N+1):
        p = spf[n]; m = n // p
        if m % p == 0 or p <= 2*k: h[n] = 0.0
        else: h[n] = h[m] * (k/p)/(1-k/p)
    J = h.sum()
    V = 1.0
    for p in range(2*k+1, N+1):
        if spf[p] == p: V *= (1-k/p)
    return J*V
g = 0.5772156649015329
for k in (1, 2):
    for z in (10**4, 10**5, 10**6, 4*10**6):
        print(k, z, JV(z, k), math.exp(-k*g)/math.gamma(k+1))
# Monte Carlo : P(Y<=u) pour PPP(k dt/t) sur (0,1]
rng = np.random.default_rng(1)
for k in (1.0, 2.0, 2.5):
    eps = 1e-6; M = 200000
    mass = k*math.log(1/eps)
    n = rng.poisson(mass, M)
    tot = np.zeros(M)
    idx = np.repeat(np.arange(M), n)
    pts = eps**rng.random(n.sum())   # densite ~ dt/t sur (eps,1]
    np.add.at(tot, idx, pts)
    for u in (0.5, 1.0):
        print('Y', k, u, (tot <= u).mean(), math.exp(-k*g)*u**k/math.gamma(k+1))

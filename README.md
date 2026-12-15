# Separators forced by infinitesimal rigidity in general position

## Original statement

Some set of at most $d$ vertices disconnects the graph when removed.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Lemma 3.1.

## Definitions and assumptions

Fix $d\ge2$ and a simple graph on $n\ge d+2$ vertices with $dn-\binom{d+1}2$ edges. Its rigidity matrix has rank equal to the edge count at every generic placement in $\mathbb R^d$ and at every placement in general position. Generic means all coordinates are algebraically independent over $\mathbb Q$. General position requires affine independence on every subset of at most $d+1$ vertices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 6, Lemma 3.1

Lemma 3.1. Let G be a minimally d-rigid graph on at least d+ 2 vertices. If every
general-position realization of G in Rd is infinitesimally rigid, then G has a separator of
size at most d.

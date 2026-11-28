# Build the C checkers. nauty's geng is not built here; install nauty 2.8.9 separately.
CC ?= gcc
CFLAGS ?= -O3 -march=native
.PHONY: all clean
all: arrow1 arrow2 experiments/mrh experiments/mrh32 verify_mrh verify_mrh_g6 forcing/forcing_cert forcing/forcing ind sat/hitmatch.so
arrow1: arrow1.c
	$(CC) $(CFLAGS) -o $@ $<
arrow2: arrow2.c
	$(CC) $(CFLAGS) -o $@ $<
experiments/mrh: experiments/mrh.c
	$(CC) $(CFLAGS) -o $@ $<
experiments/mrh32: experiments/mrh32.c
	$(CC) $(CFLAGS) -o $@ $<
verify_mrh: verify_mrh.c
	$(CC) $(CFLAGS) -o $@ $<
verify_mrh_g6: verify_mrh_g6.c
	$(CC) $(CFLAGS) -o $@ $<
forcing/forcing_cert: forcing/forcing_cert.c
	$(CC) $(CFLAGS) -o $@ $<
forcing/forcing: forcing/forcing.c
	$(CC) $(CFLAGS) -o $@ $<
ind: ind.c
	$(CC) $(CFLAGS) -o $@ $<
sat/hitmatch.so: sat/hitmatch.c
	$(CC) $(CFLAGS) -shared -fPIC -o $@ $<
clean:
	rm -f arrow1 arrow2 experiments/mrh experiments/mrh32 verify_mrh verify_mrh_g6 forcing/forcing_cert forcing/forcing ind sat/hitmatch.so

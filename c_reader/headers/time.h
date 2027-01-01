/* What C's own <time.h> has, of what a program of this repository could ask */
#ifndef C_READER_TIME_H
#define C_READER_TIME_H
typedef long long time_t;
typedef long clock_t;
#define CLOCKS_PER_SEC 1000000
time_t time(time_t *now);
clock_t clock(void);
#endif

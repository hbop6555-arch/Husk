/* Soccer Superstars 2012 (Gamevil) replacement server, built into Husk: the game's official servers are gone, so its
 * connections to port 16011 are answered in-process (a C port of ss2012_server.py). State lives in Android shared storage,
 * /sdcard/gamevil/ss2012_server (league.json, event.json, my_team.bin -- the same files the PC server keeps). */
#ifndef HUSK_TL_SS2012_SERVER_H
#define HUSK_TL_SS2012_SERVER_H

#include <stdint.h>

#define HUSK_SS2012_PORT 16011

/* A connection to the game's server (any IPv4 address, port 16011): returns a host socket fd whose other end is served
 * in-process by a thread, or -1. The caller dup2()s it over the guest's socket. */
int husk_ss2012_connect(uint32_t ipv4_be, uint16_t port_host_order);

#endif
